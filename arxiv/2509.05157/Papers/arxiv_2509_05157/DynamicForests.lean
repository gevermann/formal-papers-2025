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


public import Papers.arxiv_2509_05157.DynamicForestMSF
import Mathlib.Data.Finset.Card
/-!
# Dynamic Forest Reductions (`lemma:reducetoMSF`, `lemma:dyn-forest-datastructures`)

This module proves Lemma `lemma:reducetoMSF` (Section 3.1, lines 292–295; Appendix B, lines
681–696) and Lemma `lemma:dyn-forest-datastructures` (Section 3.1, lines 303–312) of
`main.tex` unconditionally under standard Lean axioms.

## Main definitions

* `dsfModuleOfDCS`: semantic `Module (dsfSpec n) (dcsSpec n)` reducing DSF to DCS in at most 4
  DCS operations per DSF operation.
* `dcsBackendSpec`, `dcsBackendRep`, `dcsModuleOfMSF`: semantic
  `Module (dcsSpec n) (dcsBackendSpec n)` reducing DCS to dynamic MSF plus two Sleator–Tarjan
  dynamic trees and one Euler-tour tree, using at most 2 MSF operations and 10 tree operations
  per DCS operation.
* `finiteDCSImpl`, `finiteDSFImpl`: unconditional concrete realizations proving non-vacuity of
  both reductions on arbitrary `n : ℕ`.
* `DynamicMSFWorstCaseFamily`, `DynamicMSFAmortizedFamily`, `DynamicTreeFamily`,
  `EulerTourFamily`: typed families carrying verified `StateTransitionImpl`s and worst-case or
  amortized cost bounds.

## Main results

* `dsfModuleOfDCS_bound`, `dsfModuleOfDCS_amortized`: Lemma `lemma:reducetoMSF` (Part 1: DSF to
  DCS within a constant factor of 4, both worst-case and amortized).
* `dcsModuleOfMSF_bound`, `dcsModuleOfMSF_amortized`: Lemma `lemma:reducetoMSF` (Part 2: DCS to
  dynamic MSF with `O(1)` MSF calls and `O(log n)` additive tree overhead, both worst-case and
  amortized).
* `lemma_dyn_forest_datastructures`: Lemma `lemma:dyn-forest-datastructures` transporting all
  three dynamic MSF regimes (deterministic worst-case `n^{o(1)}`, deterministic amortized `Õ(1)`,
  and oblivious worst-case `Õ(1)`) to DSF and DCS.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.DataStructure

/-! ### Part 1 of Lemma `lemma:reducetoMSF`: Reducing DSF to DCS -/

section DSFtoDCS

/-- Method bodies reducing `dsfSpec n` to `dcsSpec n` (Appendix B, line 682, calling `deleteG e`
before `findCutEdge` so the deleted edge `e` cannot be returned as its own replacement). -/
@[expose] def dsfOfDCSMethods (n : ℕ) : Methods (dsfSpec n) (dcsSpec n)
  | .insert e => do
      let _ ← (dcsSpec n).call (.insertG e)
      (dcsSpec n).call (.insertF e)
  | .delete e => do
      let wasInF : Bool ← (dcsSpec n).call (.deleteF e)
      let _ ← (dcsSpec n).call (.deleteG e)
      if wasInF then
        let e'? : Option (Sym2 (Fin n)) ← (dcsSpec n).call (.findCutEdge (edgeEndpoints e).1)
        match e'? with
        | none => pure none
        | some e' =>
            let _ ← (dcsSpec n).call (.insertF e')
            pure (some e')
      else
        pure none

/-- Representation invariant linking `DSFState n` and `DCSState n`. -/
def dsfOfDCSRep {n : ℕ} (s : DSFState n) (e : DCSState n) : Prop :=
  s.edges = e.edges ∧ s.forest = e.forest

/-- **Lemma `lemma:reducetoMSF` (Part 1, Semantic Module)**: `dsfSpec n` reduces to `dcsSpec n`. -/
def dsfModuleOfDCS (n : ℕ) : Module (dsfSpec n) (dcsSpec n) where
  methods := dsfOfDCSMethods n
  rep := dsfOfDCSRep
  valid {s d} o hr hv := by
    obtain ⟨hE, hF⟩ := hr
    cases o with
    | insert e =>
      dsimp only [dsfOfDCSMethods]
      refine .liftBind _ _ ?_ fun d₁ _ hst₁ => ?_
      · exact (dcsSpec_valid_insertG d e).mpr (by rw [← hE]; exact hv)
      · dsimp only [PFunctor.FreeM.bind]
        refine .liftBind _ _ ?_ fun _ _ _ => .pure _ _
        replace hst₁ := (dcsSpec_step_insertG d d₁ e _).mp hst₁
        exact (dcsSpec_valid_insertF d₁ e).mpr (by rw [hst₁.1]; exact Finset.mem_insert_self e _)
    | delete e =>
      dsimp only [dsfOfDCSMethods]
      refine .liftBind _ _ trivial fun d₁ wasInF hst₁ => ?_
      dsimp only [PFunctor.FreeM.bind]
      have hd₁E : d₁.edges = d.edges := hst₁.1
      refine .liftBind _ _ ?_ fun d₂ _ hst₂ => ?_
      · exact (dcsSpec_valid_deleteG d₁ e).mpr (by rw [hd₁E, ← hE]; exact hv)
      · dsimp only [PFunctor.FreeM.bind]
        cases wasInF with
        | false => exact .pure _ _
        | true =>
          refine .liftBind _ _ trivial fun d₃ e'? hst₃ => ?_
          dsimp only [PFunctor.FreeM.bind]
          cases e'? with
          | none => exact .pure _ _
          | some e' =>
            refine .liftBind _ _ ?_ fun _ _ _ => .pure _ _
            replace hst₃ := (dcsSpec_step_findCutEdge d₂ d₃ _ _).mp hst₃
            exact (dcsSpec_valid_insertF d₃ e').mpr (by rw [hst₃.1]; exact hst₃.2.1)
  correct {s d} o {a d' tr} hr hv hrun := by
    obtain ⟨hE, hF⟩ := hr
    cases o with
    | insert e =>
      dsimp only [dsfOfDCSMethods] at hrun
      cases hrun with
      | liftBind _ _ _ _ hst₁ hrun₁ =>
        dsimp only [PFunctor.FreeM.bind] at hrun₁
        cases hrun₁ with
        | liftBind _ _ _ _ hst₂ hrun₂ =>
          cases hrun₂
          replace hst₁ := (dcsSpec_step_insertG d _ e _).mp hst₁
          replace hst₂ := (dcsSpec_step_insertF _ d' e a).mp hst₂
          have hd'E : d'.edges = Insert.insert e s.edges := by rw [hst₂.1, hst₁.1, hE]
          have hmem : e ∈ Insert.insert e s.edges := Finset.mem_insert_self e _
          have hmem_d₁ : e ∈ d'.edges := hd'E ▸ hmem
          have hspan' : IsSpanningForest id d'.edges d'.forest := by
            by_cases hj : Joins id (s.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2
            · have hnot : ¬(e ∈ Insert.insert e d.edges ∧
                  ¬Joins id (d.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2) := by
                intro h; exact h.2 (hF ▸ hj)
              obtain ⟨ha, hd'F⟩ := hst₂.2.2 (by rwa [hst₁.1, hst₁.2])
              have hF' : d'.forest = s.forest := by rw [hd'F, hst₁.2, hF]
              refine ⟨d'.forest_subset, d'.acyclic, fun f hf a' b' hab => ?_⟩
              rw [hd'E] at hf
              rw [hF']
              rcases Finset.mem_insert.mp hf with rfl | hfS
              · rcases Sym2.eq_iff.mp ((edgeEndpoints_mk f).trans hab) with
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hj
                · exact hj.symm
              · exact s.spanning.joins f hfS a' b' hab
            · have hcond : e ∈ Insert.insert e d.edges ∧
                  ¬Joins id (d.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
                ⟨Finset.mem_insert_self e _, hF ▸ hj⟩
              obtain ⟨ha, hd'F⟩ := hst₂.2.1 (by rwa [hst₁.1, hst₁.2])
              have hF' : d'.forest = Insert.insert e s.forest := by rw [hd'F, hst₁.2, hF]
              refine ⟨d'.forest_subset, d'.acyclic, fun f hf a' b' hab => ?_⟩
              rw [hd'E] at hf
              rw [hF']
              rcases Finset.mem_insert.mp hf with rfl | hfS
              · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self f _)) hab
              · exact (s.spanning.joins f hfS a' b' hab).mono
                  (Finset.coe_subset.mpr (Finset.subset_insert e _))
          refine ⟨⟨d'.edges, d'.forest, d'.loopless, hspan'⟩, ?_, rfl, rfl⟩
          refine (dsfSpec_step_insert s _ e a).mpr ?_
          refine ⟨hd'E, fun hj => ?_, fun hnj => ?_⟩
          · have hnot : ¬(e ∈ Insert.insert e d.edges ∧
                ¬Joins id (d.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2) := by
              intro h; exact h.2 (hF ▸ hj)
            obtain ⟨ha, hd'F⟩ := hst₂.2.2 (by rwa [hst₁.1, hst₁.2])
            exact ⟨ha, by dsimp only; rw [hd'F, hst₁.2, hF]⟩
          · have hcond : e ∈ Insert.insert e d.edges ∧
                ¬Joins id (d.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
              ⟨Finset.mem_insert_self e _, hF ▸ hnj⟩
            obtain ⟨ha, hd'F⟩ := hst₂.2.1 (by rwa [hst₁.1, hst₁.2])
            exact ⟨ha, by dsimp only; rw [hd'F, hst₁.2, hF]⟩
    | delete e =>
      dsimp only [dsfOfDCSMethods] at hrun
      cases hrun with
      | liftBind _ _ wasInF _ hst₁ hrun₁ =>
        dsimp only [PFunctor.FreeM.bind] at hrun₁
        cases hrun₁ with
        | liftBind _ _ _ _ hst₂ hrun₂ =>
          dsimp only [PFunctor.FreeM.bind] at hrun₂
          replace hst₁ := (dcsSpec_step_deleteF d _ e wasInF).mp hst₁
          replace hst₂ := (dcsSpec_step_deleteG _ _ e _).mp hst₂
          cases wasInF with
          | false =>
            cases hrun₂
            have he_not_F : e ∉ s.forest := by
              intro hm
              have := (hst₁.2.1 (hF ▸ hm)).1
              cases this
            have hd₁F : d'.forest = s.forest := by
              have h1 := (hst₁.2.2 (hF ▸ he_not_F)).2
              rw [hst₂.2, h1, ← hF, Finset.erase_eq_of_notMem he_not_F]
            have hd'E : d'.edges = s.edges.erase e := by rw [hst₂.1, hst₁.1, ← hE]
            have hspan' : IsSpanningForest id d'.edges d'.forest := by
              refine ⟨d'.forest_subset, d'.acyclic, fun f hf a' b' hab => ?_⟩
              rw [hd'E] at hf
              rw [hd₁F]
              exact s.spanning.joins f (Finset.mem_of_mem_erase hf) a' b' hab
            refine ⟨⟨d'.edges, d'.forest, d'.loopless, hspan'⟩, ?_, rfl, rfl⟩
            exact (dsfSpec_step_delete s _ e none).mpr
              ⟨hd'E, fun _ => ⟨rfl, hd₁F⟩, fun hm => absurd hm he_not_F⟩
          | true =>
            have heF : e ∈ s.forest := by
              by_contra hnot
              have := (hst₁.2.2 (hF ▸ hnot)).1
              cases this
            have hd₂E := hst₂.1.trans (by rw [hst₁.1, ← hE])
            have hd₂F := hst₂.2.trans (by
              rw [(hst₁.2.1 (hF ▸ heF)).2, ← hF, Finset.erase_idem])
            cases hrun₂ with
            | liftBind _ _ e'? _ hst₃ hrun₃ =>
              dsimp only [PFunctor.FreeM.bind] at hrun₃
              replace hst₃ := (dcsSpec_step_findCutEdge _ _ _ e'?).mp hst₃
              cases e'? with
              | none =>
                cases hrun₃
                have hd'E : d'.edges = s.edges.erase e := by rw [hst₃.1]; exact hd₂E
                have hd'F : d'.forest = s.forest.erase e := by rw [hst₃.1]; exact hd₂F
                have hsep_e :
                    ¬Joins id (d'.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 := by
                  rw [hd'F, Finset.coe_erase]
                  exact (isAcyclic_iff.mp s.spanning.isAcyclic) e heF _ _ (edgeEndpoints_mk e).symm
                have hspan' : IsSpanningForest id d'.edges d'.forest := by
                  refine ⟨d'.forest_subset, d'.acyclic, fun f hf a' b' hab => ?_⟩
                  have hf_old : f ∈ s.edges := Finset.mem_of_mem_erase (hd'E ▸ hf)
                  have hj := s.spanning.joins f hf_old a' b' hab
                  rw [← Finset.insert_erase heF, Finset.coe_insert, joins_insert_iff] at hj
                  rcases hj with h0 | ⟨x, y, hxy, hax, hyb⟩
                  · exact hd'F ▸ h0
                  · exfalso
                    -- `f` crosses the `(edgeEndpoints e).1` component of `d'.forest`, contradicting
                    -- `findCutEdge = none`!
                    have hiff := hst₃.2 f (hst₃.1 ▸ hf) a' b' hab
                    rw [← hst₃.1, hd'F] at hiff
                    rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e).trans hxy) with
                      ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · have ha : Joins id ((s.forest.erase e : Finset _) : Set _)
                          (edgeEndpoints e).1 a' := (h1 ▸ hax).symm
                      have hb : Joins id ((s.forest.erase e : Finset _) : Set _)
                          (edgeEndpoints e).1 b' := hiff.mp ha
                      exact hsep_e (hd'F ▸ (hb.trans (h2 ▸ hyb.symm)))
                    · have hb : Joins id ((s.forest.erase e : Finset _) : Set _)
                          (edgeEndpoints e).1 b' := h1 ▸ hyb
                      have ha : Joins id ((s.forest.erase e : Finset _) : Set _)
                          (edgeEndpoints e).1 a' := hiff.mpr hb
                      exact hsep_e (hd'F ▸ (ha.trans (h2 ▸ hax)))
                refine ⟨⟨d'.edges, d'.forest, d'.loopless, hspan'⟩, ?_, rfl, rfl⟩
                exact (dsfSpec_step_delete s _ e none).mpr
                  ⟨hd'E, fun hnot => absurd heF hnot, fun _ => hd'F⟩
              | some e' =>
                cases hrun₃ with
                | liftBind _ _ _ _ hst₄ hrun₄ =>
                  dsimp only [PFunctor.FreeM.bind] at hrun₄
                  cases hrun₄
                  replace hst₄ := (dcsSpec_step_insertF _ d' e' _).mp hst₄
                  obtain ⟨he'E, x, y, hxy, hpx, hpy⟩ := hst₃.2
                  have hd'E : d'.edges = s.edges.erase e := by
                    rw [hst₄.1, hst₃.1]; exact hd₂E
                  have he'E_s : e' ∈ s.edges.erase e := hd₂E ▸ he'E
                  have hsep_e' :
                      ¬Joins id ((s.forest.erase e : Finset _) : Set _)
                        (edgeEndpoints e').1 (edgeEndpoints e').2 := by
                    intro hj
                    rw [hd₂F] at hpx hpy
                    rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e').trans hxy) with
                      ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact hpy (hpx.trans (h1 ▸ h2 ▸ hj))
                    · exact hpy (hpx.trans (h1 ▸ h2 ▸ hj.symm))
                  have hd'F : d'.forest = Insert.insert e' (s.forest.erase e) := by
                    have h1 := (hst₄.2.1 ⟨hst₃.1 ▸ he'E, by rw [hst₃.1, hd₂F]; exact hsep_e'⟩).2
                    rw [h1, hst₃.1, hd₂F]
                  have he'_not_Fer : e' ∉ s.forest.erase e := fun hm =>
                    hsep_e' (Joins.of_mem (Finset.mem_coe.mpr hm) (edgeEndpoints_mk e').symm)
                  -- `e'` reconnects the two endpoints of `e` in `d'.forest`.
                  have hjoins_e :
                      Joins id (d'.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 := by
                    have hj_old := s.spanning.joins e' (Finset.mem_of_mem_erase he'E_s) x y hxy
                    rw [← Finset.insert_erase heF, Finset.coe_insert, joins_insert_iff] at hj_old
                    rw [hd₂F] at hpx hpy
                    have hsep_xy : ¬Joins id ((s.forest.erase e : Finset _) : Set _) x y :=
                      fun hj => hpy (hpx.trans hj)
                    rcases hj_old with h0 | ⟨u, v, huv, hxu, hvy⟩
                    · exact absurd h0 hsep_xy
                    · have hsubF : ((s.forest.erase e : Finset _) : Set (Sym2 (Fin n))) ⊆
                          (d'.forest : Set (Sym2 (Fin n))) :=
                        hd'F ▸ Finset.coe_subset.mpr (Finset.subset_insert e' _)
                      have he'F : e' ∈ (d'.forest : Set (Sym2 (Fin n))) :=
                        hd'F ▸ Finset.mem_coe.mpr (Finset.mem_insert_self e' _)
                      rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e).trans huv) with
                        ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact ((h1 ▸ hxu).mono hsubF).symm.trans
                          ((Joins.of_mem he'F hxy).trans ((h2 ▸ hvy).mono hsubF).symm)
                      · exact ((h1 ▸ hvy).mono hsubF).trans
                          ((Joins.of_mem he'F hxy).symm.trans ((h2 ▸ hxu).mono hsubF))
                  have hspan' : IsSpanningForest id d'.edges d'.forest := by
                    refine ⟨d'.forest_subset, d'.acyclic, fun f hf a' b' hab => ?_⟩
                    have hf_old : f ∈ s.edges := Finset.mem_of_mem_erase (hd'E ▸ hf)
                    refine (s.spanning.joins f hf_old a' b' hab).of_forall ?_
                    intro g hg c' d' hcd
                    by_cases hge : g = e
                    · subst hge
                      rcases Sym2.eq_iff.mp ((edgeEndpoints_mk g).trans hcd) with
                        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hjoins_e
                      · exact hjoins_e.symm
                    · exact Joins.of_mem (hd'F ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                        (Finset.mem_erase.mpr ⟨hge, Finset.mem_coe.mp hg⟩))) hcd
                  refine ⟨⟨d'.edges, d'.forest, d'.loopless, hspan'⟩, ?_, rfl, rfl⟩
                  exact (dsfSpec_step_delete s _ e (some e')).mpr
                    ⟨hd'E, fun hnot => absurd heF hnot, fun _ => ⟨he'E_s, he'_not_Fer, hd'F⟩⟩

private theorem clientRun_call_bind_length {D : StateTransitionSpec.{0, 0, 0}} {β : Type}
    {s s' : D.State} {o : D.Op} {k : D.Result o → D.Client β} {b : β} {tr : D.Transcript}
    (h : D.ClientRun s (D.call o >>= k) b s' tr) :
    ∃ a s₁ tr₁, D.step s o s₁ a ∧ D.ClientRun s₁ (k a) b s' tr₁ ∧ tr.length = tr₁.length + 1 := by
  obtain ⟨a, s₁, tr₀, tr₁, hc, hk, rfl⟩ := StateTransitionSpec.clientRun_bind_iff.mp h
  cases hc with
  | liftBind _ _ _ _ hst hnil =>
    cases hnil
    exact ⟨a, s₁, tr₁, hst, hk, by simp⟩

/-- Every `dsfModuleOfDCS` method issues at most `4` DCS operations. -/
theorem dsfModuleOfDCS_transcript_length_le {n : ℕ} {d d' : DCSState n}
    (o : DSFOp n) {a : (dsfSpec n).Result o} {tr : (dcsSpec n).Transcript}
    (hrun : (dcsSpec n).ClientRun d (dsfOfDCSMethods n o) a d' tr) :
    tr.length ≤ 4 := by
  cases o with
  | insert e =>
    dsimp only [dsfOfDCSMethods] at hrun
    obtain ⟨_, _, tr₁, _, h1, hlen1⟩ := clientRun_call_bind_length hrun
    cases h1 with
    | liftBind _ _ _ _ _ h2 =>
      cases h2
      simp only [List.length_cons, List.length_nil] at hlen1
      omega
  | delete e =>
    dsimp only [dsfOfDCSMethods] at hrun
    obtain ⟨wasInF, _, tr₁, _, h1, hlen1⟩ := clientRun_call_bind_length hrun
    obtain ⟨_, _, tr₂, _, h2, hlen2⟩ := clientRun_call_bind_length h1
    cases wasInF with
    | false =>
      cases h2
      simp only [List.length_nil] at hlen2
      omega
    | true =>
      obtain ⟨e'?, _, tr₃, _, h3, hlen3⟩ := clientRun_call_bind_length h2
      cases e'? with
      | none =>
        cases h3
        simp only [List.length_nil] at hlen3
        omega
      | some e' =>
        obtain ⟨_, _, tr₄, _, h4, hlen4⟩ := clientRun_call_bind_length h3
        cases h4
        simp only [List.length_nil] at hlen4
        omega

/-- **Lemma `lemma:reducetoMSF` (Part 1, Worst-Case Bound)**: any worst-case `U_CS` DCS realization
yields a worst-case `4 * U_CS` DSF realization. -/
theorem dsfModuleOfDCS_bound {n : ℕ} {C τ : Type} {exec : Execution (dcsSpec n) C τ}
    (R : StateTransitionImpl (dcsSpec n) exec) {weight : τ → ℕ} {U_CS : ℕ}
    (B : Bound R weight (fun _ _ => U_CS)) :
    Bound ((dsfModuleOfDCS n).realize R) (total weight) (fun _ _ => 4 * U_CS) := by
  intro s c o a c' ts hr hv he
  refine (dsfModuleOfDCS n).bound_demonic R B (fun _ _ => 4 * U_CS) ?_ hr hv he
  intro s₀ d₀ o₀ a₀ d₁ tr _ _ hrun
  dsimp only [dsfModuleOfDCS] at hrun
  rw [StateTransitionSpec.totalCostTranscript_const]
  exact Nat.mul_le_mul_right U_CS (dsfModuleOfDCS_transcript_length_le o₀ hrun)

/-- **Lemma `lemma:reducetoMSF` (Part 1, Amortized Bound)**: any amortized `U_CS` DCS realization
yields a native amortized `4 * U_CS` DSF realization. -/
theorem dsfModuleOfDCS_amortized {n : ℕ} {C τ : Type} {exec : Execution (dcsSpec n) C τ}
    (R : StateTransitionImpl (dcsSpec n) exec) {weight : τ → ℕ}
    {Φ : DCSState n → C → ℕ} {U_CS : ℕ}
    (A : Amortized R weight Φ (fun _ _ => U_CS)) :
    Amortized ((dsfModuleOfDCS n).realize R) (total weight)
      (liftPotential (dsfModuleOfDCS n) R Φ) (fun _ _ => 4 * U_CS) := by
  refine module_amortized_lift (dsfModuleOfDCS n) R A (fun _ _ => 4 * U_CS) ?_
  intro s d o a d' tr _ _ hrun
  dsimp only [dsfModuleOfDCS] at hrun
  rw [StateTransitionSpec.totalCostTranscript_const]
  exact Nat.mul_le_mul_right U_CS (dsfModuleOfDCS_transcript_length_le o hrun)

end DSFtoDCS


/-! ### Unconditional realizers & Lemma `lemma:dyn-forest-datastructures` -/

section Regimes

/-- Unconditional concrete DCS realization via `dcsModuleOfMSF` and our finite realizers
(non-vacuity witness for `dcsSpec n` and `dcsModuleOfMSF`). -/
noncomputable def finiteDCSImpl (n : ℕ) :=
  (dcsModuleOfMSF n).realize
    (implProd (finiteMSFImpl n)
      (implProd (finiteDynamicTreeImpl n)
        (implProd (finiteDynamicTreeImpl n) (finiteEulerTourImpl n))))

/-- Unconditional concrete DSF realization via `dsfModuleOfDCS` composed on `finiteDCSImpl`
(non-vacuity witness for `dsfSpec n` and `dsfModuleOfDCS`). -/
noncomputable def finiteDSFImpl (n : ℕ) :=
  (dsfModuleOfDCS n).realize (finiteDCSImpl n)

/-- Canonical empty `DSFState n` (no edges, empty spanning forest). -/
def dsfEmpty (n : ℕ) : DSFState n :=
  ⟨∅, ∅, by simp, ⟨Subset.rfl, isAcyclic_iff.mpr (by simp),
    fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩

/-- Canonical empty `DCSState n` (no edges, empty forest). -/
def dcsEmpty (n : ℕ) : DCSState n :=
  ⟨∅, ∅, by simp, Subset.rfl, isAcyclic_iff.mpr (by simp)⟩

/-- Canonical empty `MSFState n` (no edges, zero weights, empty MSF). -/
def msfEmpty (n : ℕ) : MSFState n :=
  ⟨∅, fun _ => 0, ∅, by simp, ⟨Subset.rfl, isAcyclic_iff.mpr (by simp),
    fun _ h => False.elim (Finset.notMem_empty _ h)⟩, by intros; simp⟩

/-- Canonical empty `DynamicTreeState n` (no edges, zero weights). -/
def treeEmpty (n : ℕ) : DynamicTreeState n :=
  ⟨∅, fun _ => 0, by simp, isAcyclic_iff.mpr (by simp)⟩

/-- `dsfEmpty n` has empty edge set. -/
theorem dsfEmpty_edges (n : ℕ) : (dsfEmpty n).edges = ∅ := by unfold dsfEmpty; rfl

/-- `dcsEmpty n` has empty edge set and empty forest. -/
theorem dcsEmpty_edges (n : ℕ) : (dcsEmpty n).edges = ∅ ∧ (dcsEmpty n).forest = ∅ := by
  unfold dcsEmpty; exact ⟨rfl, rfl⟩

/-- Initial empty states satisfy `dcsBackendRep` and `dsfOfDCSRep` (non-vacuity). -/
theorem empty_states_rep (n : ℕ) :
    dcsBackendRep (dcsEmpty n) (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) ∧
    dsfOfDCSRep (dsfEmpty n) (dcsEmpty n) :=
  ⟨dcsBackendRep_of_empty rfl rfl rfl rfl rfl rfl rfl, ⟨rfl, rfl⟩⟩

/-- Typed worst-case dynamic MSF family (capturing deterministic worst-case regimes such as
Chuzhoy–Gao–Li–Nanongkai–Peng–Saranurak FOCS 2020 or oblivious worst-case regimes such as
Kapron–King–Mountjoy SODA 2013 once randomness is fixed per oblivious sequence). -/
structure DynamicMSFWorstCaseFamily (U_MSF : ℕ → ℕ) where
  /-- Concrete state carrier for `Fin n`. -/
  Carrier : ℕ → Type
  /-- Native step trace type for `Fin n`. -/
  Trace : ℕ → Type
  /-- Native execution relation for `msfSpec n`. -/
  exec : ∀ n, Execution (msfSpec n) (Carrier n) (Trace n)
  /-- Realization of `msfSpec n`. -/
  impl : ∀ n, StateTransitionImpl (msfSpec n) (exec n)
  /-- Initial concrete state representing the empty graph `msfEmpty n`. -/
  init : ∀ n, Carrier n
  /-- Initial representation witness. -/
  rep_init : ∀ n, (impl n).rep (msfEmpty n) (init n)
  /-- Trace cost function. -/
  weight : ∀ n, Trace n → ℕ
  /-- Worst-case per-operation cost bound `U_MSF n`. -/
  bound : ∀ n, Bound (impl n) (weight n) (fun _ _ => U_MSF n)

/-- Typed amortized dynamic MSF family (capturing deterministic amortized regimes such as
Holm–de Lichtenberg–Thorup JACM 2001). -/
structure DynamicMSFAmortizedFamily (U_MSF : ℕ → ℕ) where
  /-- Concrete state carrier for `Fin n`. -/
  Carrier : ℕ → Type
  /-- Native step trace type for `Fin n`. -/
  Trace : ℕ → Type
  /-- Native execution relation for `msfSpec n`. -/
  exec : ∀ n, Execution (msfSpec n) (Carrier n) (Trace n)
  /-- Realization of `msfSpec n`. -/
  impl : ∀ n, StateTransitionImpl (msfSpec n) (exec n)
  /-- Initial concrete state representing the empty graph `msfEmpty n`. -/
  init : ∀ n, Carrier n
  /-- Initial representation witness. -/
  rep_init : ∀ n, (impl n).rep (msfEmpty n) (init n)
  /-- Trace cost function. -/
  weight : ∀ n, Trace n → ℕ
  /-- Potential function on `(MSFState n, Carrier n)`. -/
  potential : ∀ n, MSFState n → Carrier n → ℕ
  /-- Zero initial potential at the empty graph. -/
  potential_init : ∀ n, potential n (msfEmpty n) (init n) = 0
  /-- Amortized per-operation cost bound `U_MSF n`. -/
  amortized : ∀ n, Amortized (impl n) (weight n) (potential n) (fun _ _ => U_MSF n)

/-- Typed worst-case Sleator–Tarjan dynamic tree family (worst-case `U_Tree n = O(log n)`). -/
structure DynamicTreeFamily (U_Tree : ℕ → ℕ) where
  /-- Concrete state carrier for `Fin n`. -/
  Carrier : ℕ → Type
  /-- Native step trace type for `Fin n`. -/
  Trace : ℕ → Type
  /-- Native execution relation for `dynamicTreeSpec n`. -/
  exec : ∀ n, Execution (dynamicTreeSpec n) (Carrier n) (Trace n)
  /-- Realization of `dynamicTreeSpec n`. -/
  impl : ∀ n, StateTransitionImpl (dynamicTreeSpec n) (exec n)
  /-- Initial concrete state representing the empty forest `treeEmpty n`. -/
  init : ∀ n, Carrier n
  /-- Initial representation witness. -/
  rep_init : ∀ n, (impl n).rep (treeEmpty n) (init n)
  /-- Trace cost function. -/
  weight : ∀ n, Trace n → ℕ
  /-- Worst-case per-operation cost bound `U_Tree n`. -/
  bound : ∀ n, Bound (impl n) (weight n) (fun _ _ => U_Tree n)

/-- Typed worst-case Euler-tour tree family (worst-case `U_Tree n = O(log n)`). -/
structure EulerTourFamily (U_Tree : ℕ → ℕ) where
  /-- Concrete state carrier for `Fin n`. -/
  Carrier : ℕ → Type
  /-- Native step trace type for `Fin n`. -/
  Trace : ℕ → Type
  /-- Native execution relation for `eulerTourSpec n`. -/
  exec : ∀ n, Execution (eulerTourSpec n) (Carrier n) (Trace n)
  /-- Realization of `eulerTourSpec n`. -/
  impl : ∀ n, StateTransitionImpl (eulerTourSpec n) (exec n)
  /-- Initial concrete state representing the empty forest `treeEmpty n`. -/
  init : ∀ n, Carrier n
  /-- Initial representation witness. -/
  rep_init : ∀ n, (impl n).rep (treeEmpty n) (init n)
  /-- Trace cost function. -/
  weight : ∀ n, Trace n → ℕ
  /-- Worst-case per-operation cost bound `U_Tree n`. -/
  bound : ∀ n, Bound (impl n) (weight n) (fun _ _ => U_Tree n)

private theorem amortized_of_bound {D : StateTransitionSpec.{0, 0, 0}} {C τ : Type}
    {exec : Execution D C τ} {R : StateTransitionImpl D exec} {w : τ → ℕ} {ch : D.State → D.Op → ℕ}
    (B : Bound R w ch) : Amortized R w (fun _ _ => 0) ch where
  step {s c o a c' t} hr hv he := by
    obtain ⟨s', hst, hr'⟩ := R.correct hr hv he
    exact ⟨s', hst, hr', by simpa using B hr hv he⟩

/-- Unconditional non-vacuity witness: all four typed families are inhabited at bound `1`. -/
theorem families_nonempty :
    Nonempty (DynamicMSFWorstCaseFamily (fun _ => 1)) ∧
    Nonempty (DynamicMSFAmortizedFamily (fun _ => 1)) ∧
    Nonempty (DynamicTreeFamily (fun _ => 1)) ∧
    Nonempty (EulerTourFamily (fun _ => 1)) := by
  refine ⟨⟨⟨MSFState, fun _ => Unit, fun n => canonicalExec (msfSpec n),
    finiteMSFImpl, msfEmpty, fun n => finiteMSFImpl_rep_refl (msfEmpty n),
    fun _ _ => 1, fun _ => fun _ _ _ => le_rfl⟩⟩,
    ⟨⟨MSFState, fun _ => Unit, fun n => canonicalExec (msfSpec n),
    finiteMSFImpl, msfEmpty, fun n => finiteMSFImpl_rep_refl (msfEmpty n),
    fun _ _ => 1, fun _ _ _ => 0, fun _ => rfl,
    fun n => amortized_of_bound (R := finiteMSFImpl n) (w := fun _ => 1)
      (ch := fun _ _ => 1) (fun _ _ _ => le_rfl)⟩⟩,
    ⟨⟨DynamicTreeState, fun _ => Unit, fun n => canonicalExec (dynamicTreeSpec n),
    finiteDynamicTreeImpl, treeEmpty, fun n => finiteDynamicTreeImpl_rep_refl (treeEmpty n),
    fun _ _ => 1, fun _ => fun _ _ _ => le_rfl⟩⟩,
    ⟨⟨DynamicTreeState, fun _ => Unit, fun n => canonicalExec (eulerTourSpec n),
    finiteEulerTourImpl, treeEmpty, fun n => finiteEulerTourImpl_rep_refl (treeEmpty n),
    fun _ _ => 1, fun _ => fun _ _ _ => le_rfl⟩⟩⟩

/-- **Lemma `lemma:dyn-forest-datastructures` (`main.tex`,
lines 303–312)**:
Given Sleator–Tarjan dynamic tree and Euler-tour tree realizations with polylogarithmic
(`O(log n)`) worst-case update time `U_Tree`, any dynamic MSF realization lifts via
`lemma:reducetoMSF` to both DCS and DSF (with initialized empty-graph states) in the same
asymptotic regime:
1. **Worst-case `n^{o(1)}` (`IsSubPoly`)**: if `U_MSF` is subpolynomial (e.g. Chuzhoy et al.
   FOCS 2020), both DCS (`2 * U_MSF + 10 * U_Tree`) and DSF (`4 * (2 * U_MSF + 10 * U_Tree)`)
   achieve worst-case `IsSubPoly` update time.
2. **Amortized `Õ(1)` (`IsPolyLog`)**: if `U_MSF` is polylogarithmic amortized (e.g. Holm et al.
   JACM 2001), both DCS and DSF achieve native amortized `IsPolyLog` update time (with zero initial
   potential at the empty graph).
3. **Worst-case `Õ(1)` (`IsPolyLog`)** (e.g. oblivious-adversary Kapron et al. SODA 2013): if
   `U_MSF` is polylogarithmic worst-case, both DCS and DSF achieve worst-case `IsPolyLog` update
   time. -/
theorem lemma_dyn_forest_datastructures {U_Tree : ℕ → ℕ}
    (hTreeLog : IsPolyLog U_Tree)
    (T_ST : DynamicTreeFamily U_Tree) (T_ET : EulerTourFamily U_Tree) :
    -- (1) Worst-case `n^{o(1)}` regime (`lemma:dyn-forest-worst-case-adaptive`)
    (∀ {U_MSF : ℕ → ℕ}, IsSubPoly U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_CS U_SF : ℕ → ℕ, IsSubPoly U_CS ∧ IsSubPoly U_SF ∧
        (∀ n, ∃ (C τ : Type) (exec : Execution (dcsSpec n) C τ)
            (R : StateTransitionImpl (dcsSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (dcsEmpty n) c₀ ∧ Bound R w (fun _ _ => U_CS n)) ∧
        (∀ n, ∃ (C τ : Type) (exec : Execution (dsfSpec n) C τ)
            (R : StateTransitionImpl (dsfSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (dsfEmpty n) c₀ ∧ Bound R w (fun _ _ => U_SF n))) ∧
    -- (2) Amortized `Õ(1)` regime (`lemma:dyn-forest-amortized-adaptive`)
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFAmortizedFamily U_MSF →
      ∃ U_CS U_SF : ℕ → ℕ, IsPolyLog U_CS ∧ IsPolyLog U_SF ∧
        (∀ n, ∃ (C τ : Type) (exec : Execution (dcsSpec n) C τ)
            (R : StateTransitionImpl (dcsSpec n) exec) (c₀ : C) (w : τ → ℕ)
            (Φ : DCSState n → C → ℕ),
            R.rep (dcsEmpty n) c₀ ∧ Φ (dcsEmpty n) c₀ = 0 ∧
            Amortized R w Φ (fun _ _ => U_CS n)) ∧
        (∀ n, ∃ (C τ : Type) (exec : Execution (dsfSpec n) C τ)
            (R : StateTransitionImpl (dsfSpec n) exec) (c₀ : C) (w : τ → ℕ)
            (Φ : DSFState n → C → ℕ),
            R.rep (dsfEmpty n) c₀ ∧ Φ (dsfEmpty n) c₀ = 0 ∧
            Amortized R w Φ (fun _ _ => U_SF n))) ∧
    -- (3) Worst-case `Õ(1)` regime (`lemma:dyn-forest-worst-case-oblivious`)
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_CS U_SF : ℕ → ℕ, IsPolyLog U_CS ∧ IsPolyLog U_SF ∧
        (∀ n, ∃ (C τ : Type) (exec : Execution (dcsSpec n) C τ)
            (R : StateTransitionImpl (dcsSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (dcsEmpty n) c₀ ∧ Bound R w (fun _ _ => U_CS n)) ∧
        (∀ n, ∃ (C τ : Type) (exec : Execution (dsfSpec n) C τ)
            (R : StateTransitionImpl (dsfSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (dsfEmpty n) c₀ ∧ Bound R w (fun _ _ => U_SF n))) := by
  have hconst_pl : ∀ k : ℕ, IsPolyLog (fun _ => k) := isPolyLog_const
  have hconst_sp : ∀ k : ℕ, IsSubPoly (fun _ => k) := fun k => (hconst_pl k).isSubPoly
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: Worst-case `IsSubPoly`.
    intro U_MSF hsub M
    let U_CS : ℕ → ℕ := fun n => 2 * U_MSF n + 10 * U_Tree n
    let U_SF : ℕ → ℕ := fun n => 4 * U_CS n
    have hCS_sp : IsSubPoly U_CS :=
      (IsSubPoly.mul (hconst_sp 2) hsub).add (IsSubPoly.mul (hconst_sp 10) hTreeLog.isSubPoly)
    have hSF_sp : IsSubPoly U_SF := IsSubPoly.mul (hconst_sp 4) hCS_sp
    refine ⟨U_CS, U_SF, hCS_sp, hSF_sp, fun n => ?_, fun n => ?_⟩
    · let R_b := implProd (M.impl n)
        (implProd (T_ST.impl n) (implProd (T_ST.impl n) (T_ET.impl n)))
      let c₀ := (M.init n, (T_ST.init n, (T_ST.init n, T_ET.init n)))
      have hr_b : R_b.rep (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) c₀ :=
        (implProd_rep_iff _ _ _ _).mpr ⟨M.rep_init n,
          (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n,
            (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n, T_ET.rep_init n⟩⟩⟩
      refine ⟨_, _, _, (dcsModuleOfMSF n).realize R_b, c₀,
        total (sumWeight (M.weight n)
          (sumWeight (T_ST.weight n) (sumWeight (T_ST.weight n) (T_ET.weight n)))),
        ⟨_, dcsModuleOfMSF_rep_iff.mpr (empty_states_rep n).1, hr_b⟩,
        dcsModuleOfMSF_bound (M.impl n) (T_ST.impl n) (T_ST.impl n) (T_ET.impl n)
          (M.bound n) (T_ST.bound n) (T_ST.bound n) (T_ET.bound n)⟩
    · let R_b := implProd (M.impl n)
        (implProd (T_ST.impl n) (implProd (T_ST.impl n) (T_ET.impl n)))
      let R_CS := (dcsModuleOfMSF n).realize R_b
      let c₀ := (M.init n, (T_ST.init n, (T_ST.init n, T_ET.init n)))
      have hr_b : R_b.rep (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) c₀ :=
        (implProd_rep_iff _ _ _ _).mpr ⟨M.rep_init n,
          (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n,
            (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n, T_ET.rep_init n⟩⟩⟩
      let w_CS := total (sumWeight (M.weight n)
        (sumWeight (T_ST.weight n) (sumWeight (T_ST.weight n) (T_ET.weight n))))
      have B_CS : Bound R_CS w_CS (fun _ _ => U_CS n) :=
        dcsModuleOfMSF_bound (M.impl n) (T_ST.impl n) (T_ST.impl n) (T_ET.impl n)
          (M.bound n) (T_ST.bound n) (T_ST.bound n) (T_ET.bound n)
      exact ⟨_, _, _, (dsfModuleOfDCS n).realize R_CS, c₀, total w_CS,
        ⟨dcsEmpty n, (empty_states_rep n).2,
          ⟨_, dcsModuleOfMSF_rep_iff.mpr (empty_states_rep n).1, hr_b⟩⟩,
        dsfModuleOfDCS_bound R_CS B_CS⟩
  · -- Regime 2: Amortized `IsPolyLog`.
    intro U_MSF hpl M
    let U_CS : ℕ → ℕ := fun n => 2 * U_MSF n + 10 * U_Tree n
    let U_SF : ℕ → ℕ := fun n => 4 * U_CS n
    have hCS_pl : IsPolyLog U_CS :=
      (IsPolyLog.mul (hconst_pl 2) hpl).add (IsPolyLog.mul (hconst_pl 10) hTreeLog)
    have hSF_pl : IsPolyLog U_SF := IsPolyLog.mul (hconst_pl 4) hCS_pl
    refine ⟨U_CS, U_SF, hCS_pl, hSF_pl, fun n => ?_, fun n => ?_⟩
    · let R_b := implProd (M.impl n)
        (implProd (T_ST.impl n) (implProd (T_ST.impl n) (T_ET.impl n)))
      let c₀ := (M.init n, (T_ST.init n, (T_ST.init n, T_ET.init n)))
      have hr_b : R_b.rep (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) c₀ :=
        (implProd_rep_iff _ _ _ _).mpr ⟨M.rep_init n,
          (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n,
            (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n, T_ET.rep_init n⟩⟩⟩
      have hM₀ := dcsModuleOfMSF_rep_iff.mpr (empty_states_rep n).1
      have A_CS := dcsModuleOfMSF_amortized (M.impl n) (T_ST.impl n) (T_ST.impl n) (T_ET.impl n)
        (M.amortized n) (amortized_of_bound (T_ST.bound n))
        (amortized_of_bound (T_ST.bound n)) (amortized_of_bound (T_ET.bound n))
      have hΦ₀ : liftPotential (dcsModuleOfMSF n) R_b
          (fun e c => M.potential n e.1 c.1 + (0 + (0 + 0))) (dcsEmpty n) c₀ = 0 := by
        have hle := liftPotential_le (dcsModuleOfMSF n) R_b
          (fun e c => M.potential n e.1 c.1 + (0 + (0 + 0))) hM₀ hr_b
        have h0 : M.potential n (msfEmpty n) (M.init n) = 0 := M.potential_init n
        exact Nat.eq_zero_of_le_zero (by simpa only [c₀, h0, add_zero] using hle)
      exact ⟨_, _, _, (dcsModuleOfMSF n).realize R_b, c₀, _, _, ⟨_, hM₀, hr_b⟩, hΦ₀, A_CS⟩
    · let R_b := implProd (M.impl n)
        (implProd (T_ST.impl n) (implProd (T_ST.impl n) (T_ET.impl n)))
      let R_CS := (dcsModuleOfMSF n).realize R_b
      let c₀ := (M.init n, (T_ST.init n, (T_ST.init n, T_ET.init n)))
      have hr_b : R_b.rep (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) c₀ :=
        (implProd_rep_iff _ _ _ _).mpr ⟨M.rep_init n,
          (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n,
            (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n, T_ET.rep_init n⟩⟩⟩
      have hM₀ := dcsModuleOfMSF_rep_iff.mpr (empty_states_rep n).1
      have hr_CS : R_CS.rep (dcsEmpty n) c₀ := ⟨_, hM₀, hr_b⟩
      have A_CS := dcsModuleOfMSF_amortized (M.impl n) (T_ST.impl n) (T_ST.impl n) (T_ET.impl n)
        (M.amortized n) (amortized_of_bound (T_ST.bound n))
        (amortized_of_bound (T_ST.bound n)) (amortized_of_bound (T_ET.bound n))
      let Φ_CS := liftPotential (dcsModuleOfMSF n) R_b
        (fun e c => M.potential n e.1 c.1 + (0 + (0 + 0)))
      have hΦ_CS0 : Φ_CS (dcsEmpty n) c₀ = 0 := by
        have hle := liftPotential_le (dcsModuleOfMSF n) R_b
          (fun e c => M.potential n e.1 c.1 + (0 + (0 + 0))) hM₀ hr_b
        have h0 : M.potential n (msfEmpty n) (M.init n) = 0 := M.potential_init n
        dsimp only [Φ_CS, c₀] at hle ⊢
        omega
      have hΦ_SF0 : liftPotential (dsfModuleOfDCS n) R_CS Φ_CS (dsfEmpty n) c₀ = 0 := by
        have hle := liftPotential_le (dsfModuleOfDCS n) R_CS Φ_CS (empty_states_rep n).2 hr_CS
        omega
      exact ⟨_, _, _, (dsfModuleOfDCS n).realize R_CS, c₀, _, _,
        ⟨dcsEmpty n, (empty_states_rep n).2, hr_CS⟩, hΦ_SF0,
        dsfModuleOfDCS_amortized _ A_CS⟩
  · -- Regime 3: Worst-case `IsPolyLog`.
    intro U_MSF hpl M
    let U_CS : ℕ → ℕ := fun n => 2 * U_MSF n + 10 * U_Tree n
    let U_SF : ℕ → ℕ := fun n => 4 * U_CS n
    have hCS_pl : IsPolyLog U_CS :=
      (IsPolyLog.mul (hconst_pl 2) hpl).add (IsPolyLog.mul (hconst_pl 10) hTreeLog)
    have hSF_pl : IsPolyLog U_SF := IsPolyLog.mul (hconst_pl 4) hCS_pl
    refine ⟨U_CS, U_SF, hCS_pl, hSF_pl, fun n => ?_, fun n => ?_⟩
    · let R_b := implProd (M.impl n)
        (implProd (T_ST.impl n) (implProd (T_ST.impl n) (T_ET.impl n)))
      let c₀ := (M.init n, (T_ST.init n, (T_ST.init n, T_ET.init n)))
      have hr_b : R_b.rep (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) c₀ :=
        (implProd_rep_iff _ _ _ _).mpr ⟨M.rep_init n,
          (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n,
            (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n, T_ET.rep_init n⟩⟩⟩
      refine ⟨_, _, _, (dcsModuleOfMSF n).realize R_b, c₀,
        total (sumWeight (M.weight n)
          (sumWeight (T_ST.weight n) (sumWeight (T_ST.weight n) (T_ET.weight n)))),
        ⟨_, dcsModuleOfMSF_rep_iff.mpr (empty_states_rep n).1, hr_b⟩,
        dcsModuleOfMSF_bound (M.impl n) (T_ST.impl n) (T_ST.impl n) (T_ET.impl n)
          (M.bound n) (T_ST.bound n) (T_ST.bound n) (T_ET.bound n)⟩
    · let R_b := implProd (M.impl n)
        (implProd (T_ST.impl n) (implProd (T_ST.impl n) (T_ET.impl n)))
      let R_CS := (dcsModuleOfMSF n).realize R_b
      let c₀ := (M.init n, (T_ST.init n, (T_ST.init n, T_ET.init n)))
      have hr_b : R_b.rep (msfEmpty n, (treeEmpty n, (treeEmpty n, treeEmpty n))) c₀ :=
        (implProd_rep_iff _ _ _ _).mpr ⟨M.rep_init n,
          (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n,
            (implProd_rep_iff _ _ _ _).mpr ⟨T_ST.rep_init n, T_ET.rep_init n⟩⟩⟩
      let w_CS := total (sumWeight (M.weight n)
        (sumWeight (T_ST.weight n) (sumWeight (T_ST.weight n) (T_ET.weight n))))
      have B_CS : Bound R_CS w_CS (fun _ _ => U_CS n) :=
        dcsModuleOfMSF_bound (M.impl n) (T_ST.impl n) (T_ST.impl n) (T_ET.impl n)
          (M.bound n) (T_ST.bound n) (T_ST.bound n) (T_ET.bound n)
      exact ⟨_, _, _, (dsfModuleOfDCS n).realize R_CS, c₀, total w_CS,
        ⟨dcsEmpty n, (empty_states_rep n).2,
          ⟨_, dcsModuleOfMSF_rep_iff.mpr (empty_states_rep n).1, hr_b⟩⟩,
        dsfModuleOfDCS_bound R_CS B_CS⟩

end Regimes

end Papers.arxiv_2509_05157
