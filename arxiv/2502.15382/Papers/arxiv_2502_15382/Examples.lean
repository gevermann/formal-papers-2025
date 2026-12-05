module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Rubbens, Petra van den Bos, Marieke
   Huisman, "Verified Parameterized Choreographies Technical Report", arXiv:2502.15382,
   https://arxiv.org/abs/2502.15382. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15382.FormalizationNotes

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Vacuity Witnesses and End-to-End Choreographic Scenarios

This module constructs unconditional, non-degenerate joint-hypothesis witnesses (on standard Lean
axioms, with zero unproved input assumptions) instantiating every main predicate, structure, and
theorem of the formalization of *Verified Parameterized Choreographies Technical Report*
(`arXiv:2502.15382`):

1. **`witness_parameterized_pipeline_3`**: A 3-element parameterized pipeline
   `F[j := 0 .. 3]: F[j].val -> G[j + 1]: G[j + 1].buf` with initial values `10, 20, 30`,
   simultaneously satisfying `StratifiedHeap.WellFormed`, `HoldsRes` on
   `cpCommRangeContextRes (1/2) ...`, `cpCommRange_context_implies_injective_and_disjoint`,
   `injectivityAssertion_iff`, `cpCommRange_par_order_independent` (forward vs. reverse `[2,1,0]`),
   `epRangeComm_simulates_chor`, `AtomicChorStep`, and `chor_to_net_isSimulation`
   (`Cslib.LTS.IsSimulation`), producing final values `G[1].buf = 10, G[2].buf = 20, G[3].buf = 30`.
2. **`witness_two_endpoint_comm_unanimous_and_frame`**: Two distinct singular endpoints `"a"` and
   `"b"` simultaneously instantiating `ChorHeapExpr.WellScoped`, `SemUnanimous`,
   `unanimous_implies_singular_ep_agrees`, `semUnanimous_iff_ep_agrees_with_cp`,
   `evalHeap_confined_frame`, `PermMap.transfer_preserves_wellFormed`,
   `PermMap.transfer_conserves_sum`, `epComm_singular_simulates_chor`, and
   `chor_to_net_isSimulation`.
3. **`witness_self_family_shift_and_self_comm`**: Both a self-family shift
   `F[j := 0 .. 2]: F[j].out -> F[j + 1]: F[j + 1].in` (`F = G`, `"out" ≠ "in"`) and a singular
   self-communication `a: a.src -> a: a.dst` (`a = b`), confirming send-before-receive deadlock
   freedom and exact final heap values via `chor_to_net_isSimulation`.

## Main results

- `witness_parameterized_pipeline_3`.
- `witness_two_endpoint_comm_unanimous_and_frame`.
- `witness_self_family_shift_and_self_comm`.
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Witness 1: 3-Element Parameterized Pipeline (`F[0..3] -> G[j + 1]`) -/

/-- Unconditional non-degenerate joint-hypothesis witness for a 3-element parameterized pipeline
`F[j := 0 .. 3]: F[j].val -> G[j + 1]: G[j + 1].buf` with initial values `10, 20, 30`:
instantiates `cpCommRangeContextRes`, `cpCommRange_context_implies_injective_and_disjoint`,
`injectivityAssertion_iff`, `cpCommRange_par_order_independent` (comparing `[0, 1, 2]` with
`[2, 1, 0]`), `epRangeComm_simulates_chor`, and `chor_to_net_isSimulation` simultaneously. -/
theorem witness_parameterized_pipeline_3 :
    let σ : Store := fun _ => .int 0
    let h0 : StratifiedHeap :=
      { fields := fun ep f =>
          if f = "val" then
            match ep with
            | .familyMember "F" k => .int (10 * (k + 1))
            | _ => .int 0
          else .int 0
        perms := diagPerm }
    let d : PureExpr := .add (.var "j") (.intLit 1)
    let src : HeapExpr := .field (HeapExpr.ofSingularRef (.famIdx "F" (.var "j"))) "val"
    let dst : HeapExpr := .field (HeapExpr.ofSingularRef (.famIdx "G" d)) "buf"
    let s : ChorStmt :=
      .communicate "pipe" .int (.heap (.base HeapExpr.trueExpr))
        (.range "F" "j" (.intLit 0) (.intLit 3)) src (.single (.famIdx "G" d)) dst
    let hFinal := execParCommOrder σ "F" "G" "j" d "val" "buf" (rangeIntList 0 3) h0
    let predEnv : PredName → List Val → Prop := fun _ _ => True
    h0.WellFormed ∧
    HoldsRes predEnv σ h0 none
      (cpCommRangeContextRes (1 / 2) "F" "G" "j" (.intLit 0) (.intLit 3) d "val" "buf") ∧
    evalHeap σ h0 none none (injectivityAssertion "j" "k" (.intLit 0) (.intLit 3) d) =
      some (.bool true) ∧
    hFinal = execParCommOrder σ "F" "G" "j" d "val" "buf" [2, 1, 0] h0 ∧
    (∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork s σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hFinal⟩ net') ∧
    hFinal.fields (.familyMember "G" 1) "buf" = .int 10 ∧
    hFinal.fields (.familyMember "G" 2) "buf" = .int 20 ∧
    hFinal.fields (.familyMember "G" 3) "buf" = .int 30 := by
  intro σ h0 d src dst s hFinal predEnv
  have hwf : h0.WellFormed := by
    rw [StratifiedHeap.wellFormed_iff]
    exact diagPerm_wellFormed
  have hlo : evalPureInt σ (.intLit 0) = some 0 := evalPureInt_intLit σ 0
  have hhi : evalPureInt σ (.intLit 3) = some 3 := evalPureInt_intLit σ 3
  have hd_eval : ∀ k : ℤ, evalPureInt (Function.update σ "j" (.int k)) d = some (k + 1) := by
    intro k
    simp [d, evalPureInt_eq_some_iff, evalPure_add_eq]
  -- Construct explicit separating permission slices `ps k = p₁ k + p₂ k` inside `diagPerm`.
  let p₁ : ℤ → PermMap := fun k o obj fld =>
    if o = .familyMember "F" k ∧ obj = .familyMember "F" k ∧ fld = "val" then 1 / 2 else 0
  let p₂ : ℤ → PermMap := fun k o obj fld =>
    if o = .familyMember "G" (k + 1) ∧ obj = .familyMember "G" (k + 1) ∧ fld = "buf"
    then 1 else 0
  let ps : ℤ → PermMap := fun k o obj fld => p₁ k o obj fld + p₂ k o obj fld
  have hctx : HoldsRes predEnv σ h0 none
      (cpCommRangeContextRes (1 / 2) "F" "G" "j" (.intLit 0) (.intLit 3) d "val" "buf") := by
    rw [cpCommRangeContextRes_eq, holdsRes_qp_iff]
    refine ⟨0, 3, ps, hlo, hhi, ?_, ?_⟩
    · rw [PermMap.rangeSplit_iff]
      refine ⟨?_, ?_⟩
      · intro k _ _ o obj fld
        dsimp only [ps, p₁, p₂]
        split_ifs <;> norm_num
      · intro o obj fld
        have hsum_add : ∑ k ∈ Finset.Ico (0 : ℤ) 3, ps k o obj fld =
            (∑ k ∈ Finset.Ico (0 : ℤ) 3, p₁ k o obj fld) +
              (∑ k ∈ Finset.Ico (0 : ℤ) 3, p₂ k o obj fld) :=
          Finset.sum_add_distrib
        rw [hsum_add]
        have hIco : Finset.Ico (0 : ℤ) 3 = {0, 1, 2} := by decide
        rw [hIco]
        simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
          Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
        dsimp only [p₁, p₂, h0]
        by_cases hfld1 : fld = "val"
        · subst hfld1
          by_cases ho : o = obj
          · subst ho
            rw [diagPerm_self]
            cases o with
            | singular e => simp
            | familyMember F k =>
                by_cases hF : F = "F"
                · subst hF
                  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;>
                    simp [hk0, hk1, hk2] <;> norm_num
                · simp [hF]
          · rw [diagPerm_ne ho]
            have hne_all : ∀ x : RuntimeEndpoint, ¬ (o = x ∧ obj = x) := fun _ ⟨h1, h2⟩ =>
              ho (h1.trans h2.symm)
            simp [hne_all]
        · by_cases hfld2 : fld = "buf"
          · subst hfld2
            by_cases ho : o = obj
            · subst ho
              rw [diagPerm_self]
              cases o with
              | singular e => simp
              | familyMember G k =>
                  by_cases hG : G = "G"
                  · subst hG
                    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> by_cases hk3 : k = 3 <;>
                      simp [hk1, hk2, hk3]
                  · simp [hG]
            · rw [diagPerm_ne ho]
              have hne_all : ∀ x : RuntimeEndpoint, ¬ (o = x ∧ obj = x) := fun _ ⟨h1, h2⟩ =>
                ho (h1.trans h2.symm)
              simp [hne_all]
          · simp only [hfld1, hfld2, and_false, ↓reduceIte, add_zero]
            exact diagPerm_wellFormed.nonneg o obj fld
    · intro k _ _
      rw [holdsRes_star_iff]
      refine ⟨p₁ k, p₂ k, ?_, ?_, ?_⟩
      · rw [PermMap.split_iff]
        intro o obj fld
        dsimp only [ps, p₁, p₂]
        split_ifs <;> norm_num
      · rw [holdsRes_confined_iff]
        refine ⟨.familyMember "F" k, ?_, ?_⟩
        · rw [evalSingular_famIdx_eq_some_iff]
          exact ⟨k, by simp [evalPureInt_eq_some_iff], rfl⟩
        · rw [holdsRes_perm_confined_iff]
          refine ⟨.familyMember "F" k, 1 / 2, ?_, ?_, by norm_num, ?_⟩
          · simp [HeapExpr.ofSingularRef_eq, evalHeap_pure, evalPure_famIdx_eq]
          · simp [evalHeap_pure]
          · simp [p₁]
      · rw [holdsRes_confined_iff]
        refine ⟨.familyMember "G" (k + 1), ?_, ?_⟩
        · rw [evalSingular_famIdx_eq_some_iff]
          exact ⟨k + 1, hd_eval k, rfl⟩
        · rw [holdsRes_perm_confined_iff]
          refine ⟨.familyMember "G" (k + 1), 1, ?_, ?_, by norm_num, ?_⟩
          · have hdp : evalPure (Function.update σ "j" (.int k)) d = some (.int (k + 1)) :=
              (evalPureInt_eq_some_iff _ d (k + 1)).mp (hd_eval k)
            simp [HeapExpr.ofSingularRef_eq, evalHeap_pure, evalPure_famIdx_eq, hdp]
          · simp [evalHeap_pure]
          · simp [p₂]
  -- Extract totality, injectivity, and disjointness directly via our separation-logic theorem.
  obtain ⟨htot, hinj, hdisj⟩ := cpCommRange_context_implies_injective_and_disjoint
    predEnv σ h0 hwf (1 / 2) (by norm_num) "F" "G" "j" (.intLit 0) (.intLit 3) d "val" "buf"
    0 3 hlo hhi hctx
  have hinj_expr : evalHeap σ h0 none none
      (injectivityAssertion "j" "k" (.intLit 0) (.intLit 3) d) = some (.bool true) := by
    rw [injectivityAssertion_iff σ h0 "j" "k" (.intLit 0) (.intLit 3) d 0 3
      (by decide) hlo hhi (by simp) (by simp) (by simp [d]) htot]
    exact hinj
  -- Permutation confluence: `[0, 1, 2]` vs. reversed `[2, 1, 0]`.
  have horder : hFinal = execParCommOrder σ "F" "G" "j" d "val" "buf" [2, 1, 0] h0 := by
    apply cpCommRange_par_order_independent σ "F" "G" "j" d "val" "buf" h0
      (rangeIntList 0 3) [2, 1, 0] (nodup_rangeIntList 0 3) (by decide)
    · intro k
      rw [mem_rangeIntList]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro k hk
      exact htot k (mem_rangeIntList.mp hk).1 (mem_rangeIntList.mp hk).2
    · intro k₁ hk₁ k₂ hk₂ d₁ d₂ hd₁ hd₂ heq
      exact hinj k₁ k₂ d₁ d₂ (mem_rangeIntList.mp hk₁).1 (mem_rangeIntList.mp hk₁).2
        (mem_rangeIntList.mp hk₂).1 (mem_rangeIntList.mp hk₂).2 hd₁ hd₂ heq
    · intro k₁ hk₁ k₂ hk₂ d₂ hd₂
      exact hdisj k₁ k₂ d₂ (mem_rangeIntList.mp hk₁).1 (mem_rangeIntList.mp hk₁).2
        (mem_rangeIntList.mp hk₂).1 (mem_rangeIntList.mp hk₂).2 hd₂
  -- End-to-end distributed simulation via `Cslib.LTS.IsSimulation`.
  have hinv : ∀ m : ℤ, ∃ dInv, invertIndexExpr "j" d (.intLit m) = some dInv := by
    intro m
    exact ⟨.sub (.intLit m) (.intLit 1),
      invertIndexExpr_add_const "j" (.intLit 1) (.intLit m) (by simp)⟩
  have hstep : AtomicChorStep ⟨s, σ, h0⟩ .step ⟨.skip, σ, hFinal⟩ :=
    AtomicChorStep.commRange σ h0 "pipe" .int (.heap (.base HeapExpr.trueExpr))
      "F" "G" "j" (.intLit 0) (.intLit 3) d "val" "buf" 0 3 hlo hhi hinv
      (fun k _ _ => by simp [h0])
      (fun k _ _ => ⟨k + 1, hd_eval k, by simp [h0]⟩)
      hdisj
  have hsim : ∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork s σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hFinal⟩ net' :=
    chor_to_net_isSimulation (chorNetRel_projectNetwork s σ h0) .step ⟨.skip, σ, hFinal⟩
      ((atomicChorLTS_tr_iff _ _ _).mpr hstep)
  -- Concrete field readout after parallel communication.
  have hspec := execParCommOrder_field_spec σ "F" "G" "j" d "val" "buf" (rangeIntList 0 3) h0
    (nodup_rangeIntList 0 3)
    (fun k hk => htot k (mem_rangeIntList.mp hk).1 (mem_rangeIntList.mp hk).2)
    (fun k₁ hk₁ k₂ hk₂ d₁ d₂ hd₁ hd₂ heq =>
      hinj k₁ k₂ d₁ d₂ (mem_rangeIntList.mp hk₁).1 (mem_rangeIntList.mp hk₁).2
        (mem_rangeIntList.mp hk₂).1 (mem_rangeIntList.mp hk₂).2 hd₁ hd₂ heq)
    (fun k₁ hk₁ k₂ hk₂ d₂ hd₂ =>
      hdisj k₁ k₂ d₂ (mem_rangeIntList.mp hk₁).1 (mem_rangeIntList.mp hk₁).2
        (mem_rangeIntList.mp hk₂).1 (mem_rangeIntList.mp hk₂).2 hd₂)
  have hf1 : hFinal.fields (.familyMember "G" 1) "buf" = .int 10 := by
    have h0m : (0 : ℤ) ∈ rangeIntList 0 3 := mem_rangeIntList.mpr (by omega)
    simpa [h0] using hspec.2.1 0 h0m 1 (hd_eval 0)
  have hf2 : hFinal.fields (.familyMember "G" 2) "buf" = .int 20 := by
    have h1m : (1 : ℤ) ∈ rangeIntList 0 3 := mem_rangeIntList.mpr (by omega)
    simpa [h0] using hspec.2.1 1 h1m 2 (hd_eval 1)
  have hf3 : hFinal.fields (.familyMember "G" 3) "buf" = .int 30 := by
    have h2m : (2 : ℤ) ∈ rangeIntList 0 3 := mem_rangeIntList.mpr (by omega)
    simpa [h0] using hspec.2.1 2 h2m 3 (hd_eval 2)
  exact ⟨hwf, hctx, hinj_expr, horder, hsim, hf1, hf2, hf3⟩

/-! ## Witness 2: Two-Endpoint Unanimity, Framing, Permission Transfer, and Communication -/

/-- Unconditional non-degenerate joint-hypothesis witness with two distinct singular endpoints
`"a"` and `"b"`, simultaneously instantiating:
- `ChorHeapExpr.WellScoped`, `SemUnanimous`, `unanimous_implies_singular_ep_agrees`, and
  `semUnanimous_iff_ep_agrees_with_cp` on `(\endpoint a; a.x == 7) && (\endpoint b; b.y == 7)`,
- `evalHeap_confined_frame` (mutating `b.z` does not affect `"a"`'s confined expression),
- `PermMap.transfer_preserves_wellFormed` and `PermMap.transfer_conserves_sum` (transferring `1/2`
  permission on `a.x` from `"a"` to `"b"`), and
- `chor_to_net_isSimulation` on `"msg": a: a.x -> b: b.z`. -/
theorem witness_two_endpoint_comm_unanimous_and_frame :
    let σ : Store := fun _ => .int 0
    let h0 : StratifiedHeap :=
      { fields := fun ep f =>
          if ep = .singular "a" ∧ f = "x" then .int 7
          else if ep = .singular "b" ∧ f = "y" then .int 7
          else .int 0
        perms := diagPerm }
    let eA : HeapExpr :=
      .eq (.field (HeapExpr.ofSingularRef (.singular "a")) "x") (.pure (.intLit 7))
    let eB : HeapExpr :=
      .eq (.field (HeapExpr.ofSingularRef (.singular "b")) "y") (.pure (.intLit 7))
    let H : ChorHeapExpr :=
      .and (.endpoint (.single (.singular "a")) eA) (.endpoint (.single (.singular "b")) eB)
    let δ : RuntimeEndpoint → FieldName → ℚ := fun obj fld =>
      if obj = .singular "a" ∧ fld = "x" then 1 / 2 else 0
    let sComm : ChorStmt :=
      .communicate "msg" .int (.heap (.base HeapExpr.trueExpr))
        (.single (.singular "a")) (.field (HeapExpr.ofSingularRef (.singular "a")) "x")
        (.single (.singular "b")) (.field (HeapExpr.ofSingularRef (.singular "b")) "z")
    let hAfter := h0.writeField (.singular "b") "z" (.int 7)
    h0.WellFormed ∧
    H.WellScoped σ ∧
    SemUnanimous σ h0 H ∧
    evalHeap σ h0 none none (unanimousExpr H) = some (.bool true) ∧
    evalHeap σ h0 none (some (.singular "a")) (epChorHeap (.singular "a") H) = some (.bool true) ∧
    evalHeap σ h0 none none (cpChorHeap H) = some (.bool true) ∧
    evalHeap σ (h0.writeField (.singular "b") "z" (.int 99)) none (some (.singular "a")) eA =
      evalHeap σ h0 none (some (.singular "a")) eA ∧
    (h0.perms.transfer (.singular "a") (.singular "b") δ).WellFormed ∧
    (∑ o ∈ ({.singular "a", .singular "b"} : Finset RuntimeEndpoint),
      h0.perms.transfer (.singular "a") (.singular "b") δ o (.singular "a") "x") = 1 ∧
    (∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork sComm σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hAfter⟩ net') ∧
    hAfter.fields (.singular "b") "z" = .int 7 ∧
    hAfter.fields (.singular "a") "x" = .int 7 := by
  intro σ h0 eA eB H δ sComm hAfter
  have hwf : h0.WellFormed := by
    rw [StratifiedHeap.wellFormed_iff]
    exact diagPerm_wellFormed
  have hws : H.WellScoped σ := by
    rw [ChorHeapExpr.wellScoped_and_iff, ChorHeapExpr.wellScoped_single_iff,
      ChorHeapExpr.wellScoped_single_iff]
    exact ⟨⟨.singular "a", evalSingular_singular σ "a"⟩,
      ⟨.singular "b", evalSingular_singular σ "b"⟩⟩
  have ha_ep : evalHeap σ h0 none (some (.singular "a")) (epChorHeap (.singular "a") H) =
      some (.bool true) := by
    rw [epAnd_eq, epExpr_eq, epExprSkip_eq _ _ _ (by simp)]
    simp [eA, evalHeap_and_eq, evalHeap_eq_eq, evalHeap_field_eq, HeapExpr.ofSingularRef_eq,
      evalHeap_pure, SingularRef.toPureExpr_singular, h0]
  have hb_ep : evalHeap σ h0 none (some (.singular "b")) (epChorHeap (.singular "b") H) =
      some (.bool true) := by
    rw [epAnd_eq, epExprSkip_eq _ _ _ (by simp), epExpr_eq]
    simp [eB, evalHeap_and_eq, evalHeap_eq_eq, evalHeap_field_eq, HeapExpr.ofSingularRef_eq,
      evalHeap_pure, SingularRef.toPureExpr_singular, h0]
  have hcov_cases : ∀ p, (∃ α ∈ H.targets, p ∈ evalTarget σ α) →
      p = .singular "a" ∨ p = .singular "b" := by
    rintro p ⟨α, hα, hp⟩
    simp only [H, ChorHeapExpr.targets_and, ChorHeapExpr.targets_endpoint, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl
    · rw [mem_evalTarget_single, evalSingular_singular] at hp
      exact Or.inl (Option.some.inj hp).symm
    · rw [mem_evalTarget_single, evalSingular_singular] at hp
      exact Or.inr (Option.some.inj hp).symm
  have hsem : SemUnanimous σ h0 H := by
    rw [semUnanimous_iff]
    intro p q hp hq
    rcases hcov_cases p hp with rfl | rfl <;> rcases hcov_cases q hq with rfl | rfl
    · rfl
    · simp only [RuntimeEndpoint.toSingularRef_singular]
      rw [ha_ep, hb_ep]
    · simp only [RuntimeEndpoint.toSingularRef_singular]
      rw [hb_ep, ha_ep]
    · rfl
  have hglob : evalHeap σ h0 none none (cpChorHeap H) = some (.bool true) := by
    have hcovA : ∃ α ∈ H.targets, RuntimeEndpoint.singular "a" ∈ evalTarget σ α :=
      ⟨.single (.singular "a"), by simp [H],
        by rw [mem_evalTarget_single]; exact evalSingular_singular σ "a"⟩
    exact (semUnanimous_iff_ep_agrees_with_cp σ h0 H hws hsem hcovA).mp
      (by simpa only [RuntimeEndpoint.toSingularRef_singular] using ha_ep)
  have hun_expr : evalHeap σ h0 none none (unanimousExpr H) = some (.bool true) := by
    have htargets : H.targets = [.single (.singular "a"), .single (.singular "b")] := by
      simp [H]
    rw [unanimousExpr_eq_conjAll, htargets]
    simp only [List.map_cons, List.map_nil, HeapExpr.conjAll_cons_cons,
      HeapExpr.conjAll_singleton, unanimousAtTarget_single]
    rw [evalHeap_and_eq, evalHeap_eq_eq, evalHeap_eq_eq]
    have hca := cpChorHeapConfined_eq_epChorHeap σ h0 (.singular "a") H
    have hcb := cpChorHeapConfined_eq_epChorHeap σ h0 (.singular "b") H
    simp only [RuntimeEndpoint.toSingularRef_singular] at hca hcb
    rw [hca, hcb, ha_ep, hb_ep, hglob]
    simp
  have ha_agree := unanimous_implies_singular_ep_agrees σ h0 H (.singular "a") true
    (by simp [H]) hun_expr hglob
  have heA_unc : eA.isUnconfined := by
    apply HeapExpr.isUnconfined_eq
    · apply HeapExpr.isUnconfined_field
      rw [HeapExpr.ofSingularRef_eq]
      exact HeapExpr.isUnconfined_pure _
    · exact HeapExpr.isUnconfined_pure _
  have hframe : evalHeap σ (h0.writeField (.singular "b") "z" (.int 99))
      none (some (.singular "a")) eA = evalHeap σ h0 none (some (.singular "a")) eA :=
    evalHeap_confined_frame (h₁ := h0.writeField (.singular "b") "z" (.int 99)) (h₂ := h0)
      none (.singular "a")
      (fun _ _ => by rw [StratifiedHeap.writeField_perms])
      (fun obj fld hpos => by
        have hne_b : obj ≠ .singular "b" := by
          intro heq
          subst heq
          have hzero : (h0.writeField (.singular "b") "z" (.int 99)).perms
              (.singular "a") (.singular "b") fld = 0 := by
            rw [StratifiedHeap.writeField_perms]
            exact diagPerm_ne (by simp) fld
          linarith
        exact StratifiedHeap.writeField_ne h0 (Or.inl hne_b) (.int 99))
      eA heA_unc σ
  have htr_wf : (h0.perms.transfer (.singular "a") (.singular "b") δ).WellFormed := by
    apply PermMap.transfer_preserves_wellFormed diagPerm_wellFormed
    · intro obj fld
      dsimp only [δ]
      split_ifs <;> norm_num
    · intro obj fld
      dsimp only [δ, h0]
      split_ifs with h1
      · rcases h1 with ⟨rfl, rfl⟩
        rw [diagPerm_self]
        norm_num
      · exact diagPerm_wellFormed.nonneg _ _ _
  have htr_sum : (∑ o ∈ ({.singular "a", .singular "b"} : Finset RuntimeEndpoint),
      h0.perms.transfer (.singular "a") (.singular "b") δ o (.singular "a") "x") = 1 := by
    rw [PermMap.transfer_conserves_sum h0.perms (.singular "a") (.singular "b") δ
      {.singular "a", .singular "b"} (by simp) (by simp) (.singular "a") "x"]
    have hne : RuntimeEndpoint.singular "a" ≠ .singular "b" := by simp
    rw [Finset.sum_pair hne]
    simp [h0, diagPerm_self, diagPerm_ne hne.symm]
  have hstep : AtomicChorStep ⟨sComm, σ, h0⟩ .step ⟨.skip, σ, hAfter⟩ :=
    AtomicChorStep.commSingle σ h0 "msg" .int (.heap (.base HeapExpr.trueExpr))
      "a" "b" (.singular "b") (.field (HeapExpr.ofSingularRef (.singular "a")) "x")
      (HeapExpr.ofSingularRef (.singular "b")) "z" (.int 7)
      (by simp [evalHeap_field_eq, HeapExpr.ofSingularRef_eq, evalHeap_pure,
        SingularRef.toPureExpr_singular, h0])
      (by simp [HeapExpr.ofSingularRef_eq, evalHeap_pure, SingularRef.toPureExpr_singular])
      (by simp [h0])
  have hsim : ∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork sComm σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hAfter⟩ net' :=
    chor_to_net_isSimulation (chorNetRel_projectNetwork sComm σ h0) .step ⟨.skip, σ, hAfter⟩
      ((atomicChorLTS_tr_iff _ _ _).mpr hstep)
  have hbz : hAfter.fields (.singular "b") "z" = .int 7 :=
    StratifiedHeap.writeField_self h0 (.singular "b") "z" (.int 7)
  have hax : hAfter.fields (.singular "a") "x" = .int 7 := by
    rw [StratifiedHeap.writeField_ne h0 (Or.inr (by decide))]
    simp [h0]
  exact ⟨hwf, hws, hsem, hun_expr,
    by simpa only [RuntimeEndpoint.toSingularRef_singular] using ha_agree,
    hglob, hframe, htr_wf, htr_sum, hsim, hbz, hax⟩

/-! ## Witness 3: Self-Family Shift (`F = G`) and Singular Self-Communication (`a = b`) -/

/-- Unconditional non-degenerate joint-hypothesis witness exercising send-before-receive deadlock
freedom (`main.tex:948`) on BOTH:
1. A self-family shift `F[j := 0 .. 2]: F[j].out -> F[j + 1]: F[j + 1].in` (`F = G`, `"out" ≠ "in"`,
   shifting `100, 200` to `F[1].in = 100, F[2].in = 200`), and
2. A singular self-communication `a: a.src -> a: a.dst` (`a = b`, copying `42` from `a.src` to
   `a.dst`), both via `chor_to_net_isSimulation` (`Cslib.LTS.IsSimulation`). -/
theorem witness_self_family_shift_and_self_comm :
    let σ : Store := fun _ => .int 0
    let h0 : StratifiedHeap :=
      { fields := fun ep f =>
          if ep = .familyMember "F" 0 ∧ f = "out" then .int 100
          else if ep = .familyMember "F" 1 ∧ f = "out" then .int 200
          else if ep = .singular "a" ∧ f = "src" then .int 42
          else .int 0
        perms := diagPerm }
    let d : PureExpr := .add (.var "j") (.intLit 1)
    let sShift : ChorStmt :=
      .communicate "shift" .int (.heap (.base HeapExpr.trueExpr))
        (.range "F" "j" (.intLit 0) (.intLit 2))
        (.field (HeapExpr.ofSingularRef (.famIdx "F" (.var "j"))) "out")
        (.single (.famIdx "F" d))
        (.field (HeapExpr.ofSingularRef (.famIdx "F" d)) "in")
    let hShift := execParCommOrder σ "F" "F" "j" d "out" "in" (rangeIntList 0 2) h0
    let sSelf : ChorStmt :=
      .communicate "self" .int (.heap (.base HeapExpr.trueExpr))
        (.single (.singular "a")) (.field (HeapExpr.ofSingularRef (.singular "a")) "src")
        (.single (.singular "a")) (.field (HeapExpr.ofSingularRef (.singular "a")) "dst")
    let hSelf := h0.writeField (.singular "a") "dst" (.int 42)
    h0.WellFormed ∧
    (∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork sShift σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hShift⟩ net') ∧
    hShift.fields (.familyMember "F" 1) "in" = .int 100 ∧
    hShift.fields (.familyMember "F" 2) "in" = .int 200 ∧
    (∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork sSelf σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hSelf⟩ net') ∧
    hSelf.fields (.singular "a") "dst" = .int 42 := by
  intro σ h0 d sShift hShift sSelf hSelf
  have hwf : h0.WellFormed := by
    rw [StratifiedHeap.wellFormed_iff]
    exact diagPerm_wellFormed
  have hlo : evalPureInt σ (.intLit 0) = some 0 := evalPureInt_intLit σ 0
  have hhi : evalPureInt σ (.intLit 2) = some 2 := evalPureInt_intLit σ 2
  have hd_eval : ∀ k : ℤ, evalPureInt (Function.update σ "j" (.int k)) d = some (k + 1) := by
    intro k
    simp [d, evalPureInt_eq_some_iff, evalPure_add_eq]
  have hinv : ∀ m : ℤ, ∃ dInv, invertIndexExpr "j" d (.intLit m) = some dInv := by
    intro m
    exact ⟨.sub (.intLit m) (.intLit 1),
      invertIndexExpr_add_const "j" (.intLit 1) (.intLit m) (by simp)⟩
  have hdisj : ∀ k₁ k₂ d₂ : ℤ, 0 ≤ k₁ → k₁ < 2 → 0 ≤ k₂ → k₂ < 2 →
      evalPureInt (Function.update σ "j" (.int k₂)) d = some d₂ →
      (RuntimeEndpoint.familyMember "F" k₁, "out") ≠
        (RuntimeEndpoint.familyMember "F" d₂, "in") := by
    intro _ _ _ _ _ _ _ _ heq
    simp at heq
  have hstep_shift : AtomicChorStep ⟨sShift, σ, h0⟩ .step ⟨.skip, σ, hShift⟩ :=
    AtomicChorStep.commRange σ h0 "shift" .int (.heap (.base HeapExpr.trueExpr))
      "F" "F" "j" (.intLit 0) (.intLit 2) d "out" "in" 0 2 hlo hhi hinv
      (fun k _ _ => by simp [h0])
      (fun k _ _ => ⟨k + 1, hd_eval k, by simp [h0]⟩)
      hdisj
  have hsim_shift : ∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork sShift σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hShift⟩ net' :=
    chor_to_net_isSimulation (chorNetRel_projectNetwork sShift σ h0) .step ⟨.skip, σ, hShift⟩
      ((atomicChorLTS_tr_iff _ _ _).mpr hstep_shift)
  have hspec := execParCommOrder_field_spec σ "F" "F" "j" d "out" "in" (rangeIntList 0 2) h0
    (nodup_rangeIntList 0 2)
    (fun k _ => ⟨k + 1, hd_eval k⟩)
    (fun k₁ _ k₂ _ d₁ d₂ hd₁ hd₂ heq => by
      rw [hd_eval k₁, Option.some.injEq] at hd₁
      rw [hd_eval k₂, Option.some.injEq] at hd₂
      omega)
    (fun k₁ hk₁ k₂ hk₂ d₂ hd₂ =>
      hdisj k₁ k₂ d₂ (mem_rangeIntList.mp hk₁).1 (mem_rangeIntList.mp hk₁).2
        (mem_rangeIntList.mp hk₂).1 (mem_rangeIntList.mp hk₂).2 hd₂)
  have hf1 : hShift.fields (.familyMember "F" 1) "in" = .int 100 := by
    have h0m : (0 : ℤ) ∈ rangeIntList 0 2 := mem_rangeIntList.mpr (by omega)
    simpa [h0] using hspec.2.1 0 h0m 1 (hd_eval 0)
  have hf2 : hShift.fields (.familyMember "F" 2) "in" = .int 200 := by
    have h1m : (1 : ℤ) ∈ rangeIntList 0 2 := mem_rangeIntList.mpr (by omega)
    simpa [h0] using hspec.2.1 1 h1m 2 (hd_eval 1)
  have hstep_self : AtomicChorStep ⟨sSelf, σ, h0⟩ .step ⟨.skip, σ, hSelf⟩ :=
    AtomicChorStep.commSingle σ h0 "self" .int (.heap (.base HeapExpr.trueExpr))
      "a" "a" (.singular "a") (.field (HeapExpr.ofSingularRef (.singular "a")) "src")
      (HeapExpr.ofSingularRef (.singular "a")) "dst" (.int 42)
      (by simp [evalHeap_field_eq, HeapExpr.ofSingularRef_eq, evalHeap_pure,
        SingularRef.toPureExpr_singular, h0])
      (by simp [HeapExpr.ofSingularRef_eq, evalHeap_pure, SingularRef.toPureExpr_singular])
      (by simp [h0])
  have hsim_self : ∃ net' : NetworkConfig,
      netMacroLTS.Tr (projectNetwork sSelf σ h0) .step net' ∧
      ChorNetRel ⟨.skip, σ, hSelf⟩ net' :=
    chor_to_net_isSimulation (chorNetRel_projectNetwork sSelf σ h0) .step ⟨.skip, σ, hSelf⟩
      ((atomicChorLTS_tr_iff _ _ _).mpr hstep_self)
  have hdst : hSelf.fields (.singular "a") "dst" = .int 42 :=
    StratifiedHeap.writeField_self h0 (.singular "a") "dst" (.int 42)
  exact ⟨hwf, hsim_shift, hf1, hf2, hsim_self, hdst⟩

end Papers.arxiv_2502_15382
