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

public import Papers.arxiv_2509_05157.KForestAlgorithm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Implicit Contraction Construction (`proposition:contract`)

This module formalizes Section 4.2 (`proposition:contract`, lines 479–513) of
`main.tex` unconditionally under standard Lean axioms.

## Main definitions

* `membershipSpec`, `directMembershipImpl`: stateful membership-query specification on
  `Sym2 (Fin n)` with cost `μ` (instantiated at `μ = O(log n)` via `Cslib.DataStructure.AVLTree`
  in `Sparsifier.lean`).
* `contractSpec`, `contractCharge`, `peelStack`, `reinsertDSF`, `contractClient`: stack-peeling
  client over `specProd (dsfSpec n) (membershipSpec n E_check)` computing the exact contracted
  graph `H = G / E_con` from a superset `E_check ⊇ E_pre` disjoint from `E_con` and restoring DSF
  to `G`.

## Main results

* `contractClient_valid_and_post`: full demonic validity, exact component recovery, candidate
  coverage `E_pre ⊆ L ⊆ E_check`, DSF state restoration, and transcript cost bound.
* `filter_preservedEdges_and_contractedWeight`: filtering `L` by distinct `F_con`-components
  recovers the exact preserved edges and `contractedWeight` of `H = G / E_con`.
* `proposition_contract`, `proposition_contract_amortized`: Proposition `proposition:contract`
  (computes `H = G / E_con` in time `O(n * μ + |E_check| * (U_SF + μ))`, both worst-case and
  amortized, restoring DSF).
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut Cslib.DataStructure

/-! ### Section 4.2: Building the Contracted Graph (`proposition:contract`) -/

section ContractAlgorithm

/-- Stateful membership-query specification for a finite edge set `S : Finset (Sym2 (Fin n))`
(Section 4.2, parameterized by membership-query cost `μ`, later instantiated via `AVLTree` at
`μ = O(log n)`). -/
@[expose] def membershipSpec (n : ℕ) (S : Finset (Sym2 (Fin n))) :
    StateTransitionSpec.{0, 0, 0} where
  State := Unit
  Op := Sym2 (Fin n)
  Result := fun _ => Bool
  valid _ _ := True
  step _ e _ ans := ans = true ↔ e ∈ S

/-- Unconditional concrete realization of `membershipSpec n S` at unit cost (non-vacuity). -/
noncomputable def directMembershipImpl (n : ℕ) (S : Finset (Sym2 (Fin n))) :
    StateTransitionImpl (membershipSpec n S) (canonicalExec (membershipSpec n S)) where
  rep _ _ := True
  correct _ _ he := ⟨(), he, trivial⟩
  total e _ _ := by
    classical
    exact ⟨decide (e ∈ S), (), (), decide_eq_true_iff⟩

/-- Combined stateful interface for Proposition `proposition:contract`: DSF paired with
`membershipSpec n E_check`. -/
@[expose] def contractSpec (n : ℕ) (E_check : Finset (Sym2 (Fin n))) :
    StateTransitionSpec.{0, 0, 0} :=
  specProd (dsfSpec n) (membershipSpec n E_check)

/-- Additive charge on `contractSpec n E_check` assigning `U_SF` per DSF op and `μ` per membership
query. -/
@[expose] def contractCharge (n : ℕ) (E_check : Finset (Sym2 (Fin n))) (U_SF μ : ℕ) :
    (contractSpec n E_check).State → (contractSpec n E_check).Op → ℕ :=
  sumCharge (fun _ _ => U_SF) (fun _ _ => μ)

private theorem contractCharge_inl {n U_SF μ : ℕ} {E_check : Finset (Sym2 (Fin n))}
    (st : (contractSpec n E_check).State) (o : DSFOp n) :
    contractCharge n E_check U_SF μ st (.inl o) = U_SF := rfl

private theorem contractCharge_inr {n U_SF μ : ℕ} {E_check : Finset (Sym2 (Fin n))}
    (st : (contractSpec n E_check).State) (o : Sym2 (Fin n)) :
    contractCharge n E_check U_SF μ st (.inr o) = μ := rfl

private theorem cTotalCost_nil {n : ℕ} {E_check : Finset (Sym2 (Fin n))}
    (ch : (contractSpec n E_check).State → (contractSpec n E_check).Op → ℕ)
    (st : (contractSpec n E_check).State) :
    (contractSpec n E_check).totalCostTranscript ch st [] = 0 :=
  StateTransitionSpec.totalCostTranscript_nil _ _ _

private theorem cTotalCost_cons {n : ℕ} {E_check : Finset (Sym2 (Fin n))}
    (ch : (contractSpec n E_check).State → (contractSpec n E_check).Op → ℕ)
    (st : (contractSpec n E_check).State) (step) (tr : (contractSpec n E_check).Transcript) :
    (contractSpec n E_check).totalCostTranscript ch st (step :: tr) =
      ch st step.op + (contractSpec n E_check).totalCostTranscript ch step.nextState tr :=
  StateTransitionSpec.totalCostTranscript_cons _ _ _ _ _

private theorem cClientRun_call_bind {n : ℕ} {E_check : Finset (Sym2 (Fin n))} {β : Type}
    {st st' : (contractSpec n E_check).State} {o : (contractSpec n E_check).Op}
    {k : (contractSpec n E_check).Result o → (contractSpec n E_check).Client β}
    {b : β} {tr : (contractSpec n E_check).Transcript}
    (h : (contractSpec n E_check).ClientRun st ((contractSpec n E_check).call o >>= k) b st' tr) :
    ∃ a st₁ tr₁, (contractSpec n E_check).step st o st₁ a ∧
      (contractSpec n E_check).ClientRun st₁ (k a) b st' tr₁ ∧
      tr = ⟨o, a, st₁⟩ :: tr₁ := by
  obtain ⟨a, st₁, tr₀, tr₁, hc, hk, rfl⟩ := StateTransitionSpec.clientRun_bind_iff.mp h
  cases hc with
  | liftBind _ _ _ _ hst hnil =>
    cases hnil
    exact ⟨a, st₁, tr₁, hst, hk, rfl⟩

/-- Stack-peeling loop of Proposition `proposition:contract` (`main.tex:493–497`): pop an edge `e`
from `stack`; if `e ∈ E_check`, delete `e` from DSF, push `e` onto candidate list `L`, and push
any replacement edge `e'` onto `stack`; otherwise retain `e` in `kept`. -/
@[expose] def peelStack {n : ℕ} {E_check : Finset (Sym2 (Fin n))} :
    ℕ → List (Sym2 (Fin n)) → List (Sym2 (Fin n)) → List (Sym2 (Fin n)) →
    (contractSpec n E_check).Client (List (Sym2 (Fin n)) × List (Sym2 (Fin n)))
  | 0, _, L, kept => pure (L, kept)
  | _ + 1, [], L, kept => pure (L, kept)
  | fuel + 1, e :: rest, L, kept => do
      let inCheck : Bool ← (contractSpec n E_check).call (.inr e)
      if inCheck then
        let rep? : Option (Sym2 (Fin n)) ← (contractSpec n E_check).call (.inl (.delete e))
        match rep? with
        | none => peelStack fuel rest (e :: L) kept
        | some e' => peelStack fuel (e' :: rest) (e :: L) kept
      else
        peelStack fuel rest L (e :: kept)

/-- Re-insert every deleted candidate edge `e ∈ L` back into DSF (`main.tex:506`). -/
@[expose] def reinsertDSF {n : ℕ} {E_check : Finset (Sym2 (Fin n))} :
    List (Sym2 (Fin n)) → (contractSpec n E_check).Client Unit
  | [] => pure ()
  | e :: es => do
      let _ ← (contractSpec n E_check).call (.inl (.insert e))
      reinsertDSF es

/-- Full client for Proposition `proposition:contract` (`main.tex:493–507`): peels `E_check` edges
from `s₀.forest` to obtain candidate list `L` and spanning forest `kept` of `G[E_con]`, then
re-inserts `L` into DSF to restore `G`. -/
@[expose] def contractClient {n : ℕ} (E_check : Finset (Sym2 (Fin n)))
    (initForest : List (Sym2 (Fin n))) :
    (contractSpec n E_check).Client (List (Sym2 (Fin n)) × List (Sym2 (Fin n))) := do
  let res ← peelStack (n + E_check.card) initForest [] []
  let _ ← reinsertDSF res.1
  pure res

private theorem peelStack_valid_and_post {n U_SF μ : ℕ}
    {E_check : Finset (Sym2 (Fin n))} (s₀ : DSFState n) (fuel : ℕ) :
    ∀ {st : (contractSpec n E_check).State} {stack L kept : List (Sym2 (Fin n))},
      L.Nodup →
      L.toFinset ⊆ E_check ∩ s₀.edges →
      st.1.edges = s₀.edges \ L.toFinset →
      stack.Nodup →
      kept.Nodup →
      Disjoint kept.toFinset stack.toFinset →
      st.1.forest = kept.toFinset ∪ stack.toFinset →
      (∀ e ∈ kept, e ∉ E_check) →
      n + E_check.card ≤ kept.length + L.length + fuel →
      (contractSpec n E_check).DemonicValid st (peelStack fuel stack L kept) ∧
      ∀ {res st' tr},
        (contractSpec n E_check).ClientRun st (peelStack fuel stack L kept) res st' tr →
        res.1.Nodup ∧
        res.1.toFinset ⊆ E_check ∩ s₀.edges ∧
        st'.1.edges = s₀.edges \ res.1.toFinset ∧
        res.2.Nodup ∧
        st'.1.forest = res.2.toFinset ∧
        (∀ e ∈ res.2, e ∉ E_check) ∧
        L.length ≤ res.1.length ∧
        kept.length ≤ res.2.length ∧
        (contractSpec n E_check).totalCostTranscript (contractCharge n E_check U_SF μ) st tr ≤
          (res.2.length - kept.length) * μ + (res.1.length - L.length) * (U_SF + μ) := by
  induction fuel with
  | zero =>
    intro st stack L kept hLnd hLsub hE hsnd hknd hdisj hF hknot hfuel
    have hLcard : L.length ≤ E_check.card := by
      rw [← List.toFinset_card_of_nodup hLnd]
      exact Finset.card_le_card (hLsub.trans Finset.inter_subset_left)
    have hFcard : kept.length + stack.length ≤ n - 1 := by
      rw [← List.toFinset_card_of_nodup hknd, ← List.toFinset_card_of_nodup hsnd,
        ← Finset.card_union_of_disjoint hdisj, ← hF]
      exact card_le_sub_one_of_isAcyclic st.1.spanning.isAcyclic
    have hstack_nil : stack = [] := by
      cases stack with
      | nil => rfl
      | cons e rest =>
        simp only [List.length_cons] at hFcard
        omega
    subst hstack_nil
    refine ⟨.pure _ _, fun {res st' tr} hrun => ?_⟩
    cases hrun
    refine ⟨hLnd, hLsub, hE, hknd, by simpa using hF, hknot, le_rfl, le_rfl, ?_⟩
    rw [cTotalCost_nil]; exact Nat.zero_le _
  | succ fuel ih =>
    intro st stack L kept hLnd hLsub hE hsnd hknd hdisj hF hknot hfuel
    cases stack with
    | nil =>
      refine ⟨.pure _ _, fun {res st' tr} hrun => ?_⟩
      cases hrun
      refine ⟨hLnd, hLsub, hE, hknd, by simpa using hF, hknot, le_rfl, le_rfl, ?_⟩
      rw [cTotalCost_nil]; exact Nat.zero_le _
    | cons e rest =>
      obtain ⟨he_not_rest, hrest_nd⟩ := List.nodup_cons.mp hsnd
      have he_in_F : e ∈ st.1.forest := hF.symm ▸ Finset.mem_union_right _ (by simp)
      have he_in_E : e ∈ st.1.edges := st.1.spanning.subset he_in_F
      have he_in_s0 : e ∈ s₀.edges := (Finset.mem_sdiff.mp (hE ▸ he_in_E)).1
      have he_not_L : e ∉ L := fun hm =>
        (Finset.mem_sdiff.mp (hE ▸ he_in_E)).2 (List.mem_toFinset.mpr hm)
      have he_not_kept : e ∉ kept := fun hm =>
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm) (by simp)
      have hF_erase : st.1.forest.erase e = kept.toFinset ∪ rest.toFinset := by
        rw [hF, List.toFinset_cons]
        ext g
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hne, hg | rfl | hgr⟩
          · exact Or.inl hg
          · exact absurd rfl hne
          · exact Or.inr hgr
        · rintro (hg | hgr)
          · exact ⟨fun h => he_not_kept (List.mem_toFinset.mp (h ▸ hg)), Or.inl hg⟩
          · exact ⟨fun h => he_not_rest (List.mem_toFinset.mp (h ▸ hgr)), Or.inr (Or.inr hgr)⟩
      have hdisj_kr : Disjoint kept.toFinset rest.toFinset :=
        hdisj.mono_right (by intro g hg; simp [hg])
      constructor
      · dsimp only [peelStack]
        refine .liftBind _ _ trivial fun st₁ inCheck ⟨h1D, h1M⟩ => ?_
        dsimp only [PFunctor.FreeM.bind]
        cases inCheck with
        | false =>
          have he_not_check : e ∉ E_check := fun hm => by cases (h1M.mpr hm)
          have hdisj' : Disjoint (e :: kept).toFinset rest.toFinset := by
            rw [List.toFinset_cons, Finset.disjoint_insert_left]
            exact ⟨fun hm => he_not_rest (List.mem_toFinset.mp hm), hdisj_kr⟩
          have hF' : st₁.1.forest = (e :: kept).toFinset ∪ rest.toFinset := by
            rw [h1D, hF, List.toFinset_cons, List.toFinset_cons]
            ext g; simp
          exact (ih hLnd hLsub (h1D.symm ▸ hE) hrest_nd (List.nodup_cons.mpr ⟨he_not_kept, hknd⟩)
            hdisj' hF' (fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ he_not_check)
              (hknot g)) (by simp only [List.length_cons]; omega)).1
        | true =>
          have he_check : e ∈ E_check := h1M.mp rfl
          refine .liftBind _ _ (by change e ∈ st₁.1.edges; rw [h1D]; exact he_in_E)
            fun st₂ rep? ⟨h2D, _⟩ => ?_
          dsimp only [PFunctor.FreeM.bind]
          have hLnd' : (e :: L).Nodup := List.nodup_cons.mpr ⟨he_not_L, hLnd⟩
          have hLsub' : (e :: L).toFinset ⊆ E_check ∩ s₀.edges := by
            rw [List.toFinset_cons]
            exact Finset.insert_subset (Finset.mem_inter.mpr ⟨he_check, he_in_s0⟩) hLsub
          have h2E : st₂.1.edges = s₀.edges \ (e :: L).toFinset := by
            rw [h2D.1, h1D, hE, List.toFinset_cons]
            ext g; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
          have h2F_case := h2D.2.2 (h1D.symm ▸ he_in_F)
          cases rep? with
          | none =>
            have h2F : st₂.1.forest = kept.toFinset ∪ rest.toFinset := by
              rw [h2F_case, h1D, hF_erase]
            exact (ih hLnd' hLsub' h2E hrest_nd hknd hdisj_kr h2F hknot
              (by simp only [List.length_cons]; omega)).1
          | some e' =>
            obtain ⟨_, he'_not, h2F_eq⟩ := h2F_case
            rw [h1D, hF_erase] at he'_not h2F_eq
            have he'_not_kept : e' ∉ kept.toFinset := fun hm =>
              he'_not (Finset.mem_union_left _ hm)
            have he'_not_rest : e' ∉ rest := fun hm =>
              he'_not (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
            have hdisj' : Disjoint kept.toFinset (e' :: rest).toFinset := by
              rw [List.toFinset_cons, Finset.disjoint_insert_right]
              exact ⟨he'_not_kept, hdisj_kr⟩
            have h2F : st₂.1.forest = kept.toFinset ∪ (e' :: rest).toFinset := by
              rw [h2F_eq, List.toFinset_cons, Finset.union_insert]
            exact (ih hLnd' hLsub' h2E (List.nodup_cons.mpr ⟨he'_not_rest, hrest_nd⟩) hknd
              hdisj' h2F hknot (by simp only [List.length_cons]; omega)).1
      · intro res st' tr hrun
        dsimp only [peelStack] at hrun
        obtain ⟨inCheck, st₁, tr₁, ⟨h1D, h1M⟩, hrun₁, rfl⟩ := cClientRun_call_bind hrun
        cases inCheck with
        | false =>
          have he_not_check : e ∉ E_check := fun hm => by cases (h1M.mpr hm)
          have hdisj' : Disjoint (e :: kept).toFinset rest.toFinset := by
            rw [List.toFinset_cons, Finset.disjoint_insert_left]
            exact ⟨fun hm => he_not_rest (List.mem_toFinset.mp hm), hdisj_kr⟩
          have hF' : st₁.1.forest = (e :: kept).toFinset ∪ rest.toFinset := by
            rw [h1D, hF, List.toFinset_cons, List.toFinset_cons]
            ext g; simp
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcost⟩ :=
            (ih hLnd hLsub (h1D.symm ▸ hE) hrest_nd (List.nodup_cons.mpr ⟨he_not_kept, hknd⟩)
              hdisj' hF' (fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ he_not_check)
                (hknot g)) (by simp only [List.length_cons]; omega)).2 hrun₁
          refine ⟨h1, h2, h3, h4, h5, h6, h7, by simp only [List.length_cons] at h8; omega, ?_⟩
          rw [cTotalCost_cons, contractCharge_inr]
          dsimp only [List.length_cons] at h8 hcost ⊢
          have : (res.2.length - kept.length) * μ =
              μ + (res.2.length - (kept.length + 1)) * μ := by
            have hsub_eq : res.2.length - kept.length =
                1 + (res.2.length - (kept.length + 1)) := by omega
            rw [hsub_eq, Nat.add_mul, one_mul]
          omega
        | true =>
          have he_check : e ∈ E_check := h1M.mp rfl
          obtain ⟨rep?, st₂, tr₂, ⟨h2D, _⟩, hrun₂, rfl⟩ := cClientRun_call_bind hrun₁
          have hLnd' : (e :: L).Nodup := List.nodup_cons.mpr ⟨he_not_L, hLnd⟩
          have hLsub' : (e :: L).toFinset ⊆ E_check ∩ s₀.edges := by
            rw [List.toFinset_cons]
            exact Finset.insert_subset (Finset.mem_inter.mpr ⟨he_check, he_in_s0⟩) hLsub
          have h2E : st₂.1.edges = s₀.edges \ (e :: L).toFinset := by
            rw [h2D.1, h1D, hE, List.toFinset_cons]
            ext g; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
          have h2F_case := h2D.2.2 (h1D.symm ▸ he_in_F)
          cases rep? with
          | none =>
            have h2F : st₂.1.forest = kept.toFinset ∪ rest.toFinset := by
              rw [h2F_case, h1D, hF_erase]
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcost⟩ :=
              (ih hLnd' hLsub' h2E hrest_nd hknd hdisj_kr h2F hknot
                (by simp only [List.length_cons]; omega)).2 hrun₂
            refine ⟨h1, h2, h3, h4, h5, h6, by simp only [List.length_cons] at h7; omega, h8, ?_⟩
            rw [cTotalCost_cons, cTotalCost_cons, contractCharge_inr, contractCharge_inl]
            dsimp only [List.length_cons] at h7 hcost ⊢
            have : (res.1.length - L.length) * (U_SF + μ) =
                (U_SF + μ) + (res.1.length - (L.length + 1)) * (U_SF + μ) := by
              have hsub_eq : res.1.length - L.length =
                  1 + (res.1.length - (L.length + 1)) := by omega
              rw [hsub_eq, Nat.add_mul, one_mul]
            omega
          | some e' =>
            obtain ⟨_, he'_not, h2F_eq⟩ := h2F_case
            rw [h1D, hF_erase] at he'_not h2F_eq
            have he'_not_kept : e' ∉ kept.toFinset := fun hm =>
              he'_not (Finset.mem_union_left _ hm)
            have he'_not_rest : e' ∉ rest := fun hm =>
              he'_not (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
            have hdisj' : Disjoint kept.toFinset (e' :: rest).toFinset := by
              rw [List.toFinset_cons, Finset.disjoint_insert_right]
              exact ⟨he'_not_kept, hdisj_kr⟩
            have h2F : st₂.1.forest = kept.toFinset ∪ (e' :: rest).toFinset := by
              rw [h2F_eq, List.toFinset_cons, Finset.union_insert]
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcost⟩ :=
              (ih hLnd' hLsub' h2E (List.nodup_cons.mpr ⟨he'_not_rest, hrest_nd⟩) hknd
                hdisj' h2F hknot (by simp only [List.length_cons]; omega)).2 hrun₂
            refine ⟨h1, h2, h3, h4, h5, h6, by simp only [List.length_cons] at h7; omega, h8, ?_⟩
            rw [cTotalCost_cons, cTotalCost_cons, contractCharge_inr, contractCharge_inl]
            dsimp only [List.length_cons] at h7 hcost ⊢
            have : (res.1.length - L.length) * (U_SF + μ) =
                (U_SF + μ) + (res.1.length - (L.length + 1)) * (U_SF + μ) := by
              have hsub_eq : res.1.length - L.length =
                  1 + (res.1.length - (L.length + 1)) := by omega
              rw [hsub_eq, Nat.add_mul, one_mul]
            omega

private theorem reinsertDSF_valid_and_post {n U_SF μ : ℕ}
    {E_check : Finset (Sym2 (Fin n))} (L : List (Sym2 (Fin n))) :
    ∀ {st : (contractSpec n E_check).State},
      L.Nodup →
      (∀ e ∈ L, ¬e.IsDiag) →
      Disjoint L.toFinset st.1.edges →
      (contractSpec n E_check).DemonicValid st (reinsertDSF L) ∧
      ∀ {a st' tr}, (contractSpec n E_check).ClientRun st (reinsertDSF L) a st' tr →
        st'.1.edges = st.1.edges ∪ L.toFinset ∧
        (contractSpec n E_check).totalCostTranscript (contractCharge n E_check U_SF μ) st tr ≤
          L.length * U_SF := by
  induction L with
  | nil =>
    intro st _ _ _
    refine ⟨.pure _ _, fun hrun => ?_⟩
    cases hrun
    exact ⟨by simp, by rw [cTotalCost_nil]; exact Nat.zero_le _⟩
  | cons e es ih =>
    intro st hnd hloopless hdisj
    obtain ⟨he_not, hnd'⟩ := List.nodup_cons.mp hnd
    have he_nd : ¬e.IsDiag := hloopless e List.mem_cons_self
    have he_not_E : e ∉ st.1.edges := Finset.disjoint_left.mp hdisj (by simp)
    have hes_disj : Disjoint es.toFinset (Insert.insert e st.1.edges) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hm => he_not (List.mem_toFinset.mp hm),
        hdisj.mono_left (by intro g hg; simp [hg])⟩
    constructor
    · dsimp only [reinsertDSF]
      refine .liftBind _ _ ⟨he_nd, he_not_E⟩ fun st₁ _ ⟨h1D, _⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      exact (ih hnd'
        (fun g hg => hloopless g (List.mem_cons_of_mem e hg)) (h1D.1.symm ▸ hes_disj)).1
    · intro a st' tr hrun
      dsimp only [reinsertDSF] at hrun
      obtain ⟨_, st₁, tr₁, ⟨h1D, _⟩, hrun₁, rfl⟩ := cClientRun_call_bind hrun
      obtain ⟨hE', hcost'⟩ := (ih hnd'
        (fun g hg => hloopless g (List.mem_cons_of_mem e hg)) (h1D.1.symm ▸ hes_disj)).2 hrun₁
      refine ⟨by rw [hE', h1D.1, List.toFinset_cons]; ext g; simp, ?_⟩
      rw [cTotalCost_cons, contractCharge_inl]
      dsimp only [List.length_cons] at hcost' ⊢
      have : (es.length + 1) * U_SF = U_SF + es.length * U_SF := by ring
      omega

/-- Core demonic-validity, correctness, restoration, and cost theorem for `contractClient`
(Proposition `proposition:contract`). -/
theorem contractClient_valid_and_post {n U_SF μ : ℕ}
    {s₀ : DSFState n}
    {E_con E_check : Finset (Sym2 (Fin n))}
    (hEcon : E_con ⊆ s₀.edges)
    (hpre_sub : preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ⊆ E_check)
    (hdisj_check : Disjoint E_check E_con)
    {initForest : List (Sym2 (Fin n))}
    (hinit_nd : initForest.Nodup) (hinit_eq : initForest.toFinset = s₀.forest) :
    let st₀ : (contractSpec n E_check).State := (s₀, ())
    (contractSpec n E_check).DemonicValid st₀ (contractClient E_check initForest) ∧
    ∀ {res st' tr}, (contractSpec n E_check).ClientRun st₀ (contractClient E_check initForest)
        res st' tr →
      st'.1.edges = s₀.edges ∧
      (∀ u v : Fin n, Joins id (res.2.toFinset : Set (Sym2 (Fin n))) u v ↔
        Joins id (E_con : Set (Sym2 (Fin n))) u v) ∧
      preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ⊆ res.1.toFinset ∧
      res.1.toFinset ⊆ E_check ∩ s₀.edges ∧
      (contractSpec n E_check).totalCostTranscript (contractCharge n E_check U_SF μ) st₀ tr ≤
        n * μ + E_check.card * (2 * U_SF + μ) := by
  intro st₀
  have hpeel := peelStack_valid_and_post (U_SF := U_SF) (μ := μ) (E_check := E_check) s₀
    (n + E_check.card) (st := st₀) (stack := initForest) (L := []) (kept := [])
    List.nodup_nil (by simp) (by simp [st₀]) hinit_nd List.nodup_nil (by simp)
    (by simp [st₀, hinit_eq]) (by simp) (by simp)
  constructor
  · dsimp only [contractClient]
    refine StateTransitionSpec.DemonicValid.bind hpeel.1 fun res st₁ tr₁ hrun₁ => ?_
    obtain ⟨hLnd, hLsub, hE1, _, _, _, _, _, _⟩ := hpeel.2 hrun₁
    have hloopless : ∀ e ∈ res.1, ¬e.IsDiag := fun e he =>
      s₀.loopless e (Finset.mem_inter.mp (hLsub (List.mem_toFinset.mpr he))).2
    have hdisj : Disjoint res.1.toFinset st₁.1.edges := by rw [hE1]; exact Finset.disjoint_sdiff
    have hre := reinsertDSF_valid_and_post (U_SF := U_SF) (μ := μ) res.1 hLnd hloopless hdisj
    exact StateTransitionSpec.DemonicValid.bind hre.1 fun _ _ _ _ => .pure _ _
  · intro res st' tr hrun
    dsimp only [contractClient] at hrun
    obtain ⟨res₁, st₁, tr₁, trR₁, hrun₁, hrunR₁, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrun
    obtain ⟨_, st₂, tr₂, tr₃, hrun₂, hrun₃, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrunR₁
    cases hrun₃
    obtain ⟨hLnd, hLsub, hE1, hknd, hF1, hknot, _, _, hcost1⟩ := hpeel.2 hrun₁
    have hloopless : ∀ e ∈ res.1, ¬e.IsDiag := fun e he =>
      s₀.loopless e (Finset.mem_inter.mp (hLsub (List.mem_toFinset.mpr he))).2
    have hdisj : Disjoint res.1.toFinset st₁.1.edges := by rw [hE1]; exact Finset.disjoint_sdiff
    have hre := reinsertDSF_valid_and_post (U_SF := U_SF) (μ := μ) res.1 hLnd hloopless hdisj
    obtain ⟨hE2, hcost2⟩ := hre.2 hrun₂
    have hjoins_iff : ∀ u v : Fin n,
        Joins id (res.2.toFinset : Set (Sym2 (Fin n))) u v ↔
          Joins id (E_con : Set (Sym2 (Fin n))) u v := by
      intro u v
      constructor
      · intro hj
        refine hj.of_forall fun e he a b hab => ?_
        have he_kept : e ∈ res.2 := List.mem_toFinset.mp (Finset.mem_coe.mp he)
        have he_not_check : e ∉ E_check := hknot e he_kept
        have he_s0 : e ∈ s₀.edges :=
          (Finset.mem_sdiff.mp (hE1 ▸ st₁.1.spanning.subset (hF1.symm ▸ Finset.mem_coe.mp he))).1
        have he_not_pre : ¬IsPreservedEdge id (E_con : Set (Sym2 (Fin n))) e := fun hpre =>
          he_not_check (hpre_sub ((mem_preservedEdges_iff id s₀.edges _).mpr ⟨he_s0, hpre⟩))
        by_contra hnot
        exact he_not_pre ((isPreservedEdge_iff id _ hab).mpr
          ((ne_eq _ _).mpr fun hq => hnot ((contractMap_eq_iff id _).mp hq)))
      · intro hj
        refine hj.of_forall fun e he a b hab => ?_
        have he_con : e ∈ E_con := Finset.mem_coe.mp he
        have he_not_L : e ∉ res.1.toFinset := fun hm =>
          Finset.disjoint_left.mp hdisj_check (Finset.mem_inter.mp (hLsub hm)).1 he_con
        have he_E1 : e ∈ st₁.1.edges := hE1.symm ▸ Finset.mem_sdiff.mpr ⟨hEcon he_con, he_not_L⟩
        exact hF1 ▸ st₁.1.spanning.joins e he_E1 a b hab
    have hpre_in_L : preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ⊆ res.1.toFinset := by
      intro e he
      obtain ⟨he_s0, hpre⟩ := (mem_preservedEdges_iff id s₀.edges _).mp he
      by_contra hnot
      have he_E1 : e ∈ st₁.1.edges := hE1.symm ▸ Finset.mem_sdiff.mpr ⟨he_s0, hnot⟩
      let a := (edgeEndpoints e).1
      let b := (edgeEndpoints e).2
      have hab : e = s(a, b) := (edgeEndpoints_mk e).symm
      have hj_F1 : Joins id (res.2.toFinset : Set _) a b :=
        hF1 ▸ st₁.1.spanning.joins e he_E1 a b hab
      exact (isPreservedEdge_iff id _ hab).mp hpre
        ((contractMap_eq_iff id _).mpr ((hjoins_iff a b).mp hj_F1))
    have hLlen : res.1.length ≤ E_check.card := by
      rw [← List.toFinset_card_of_nodup hLnd]
      exact Finset.card_le_card (hLsub.trans Finset.inter_subset_left)
    have hklen : res.2.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hknd, ← hF1]
      exact card_le_n_of_isAcyclic st₁.1.spanning.isAcyclic
    refine ⟨?_, hjoins_iff, hpre_in_L, hLsub, ?_⟩
    · rw [hE2, hE1, Finset.sdiff_union_of_subset (hLsub.trans Finset.inter_subset_right)]
    · rw [StateTransitionSpec.totalCostTranscript_append _ hrun₁.validTranscript _,
        StateTransitionSpec.totalCostTranscript_append _ hrun₂.validTranscript _,
        cTotalCost_nil]
      simp only [List.length_nil, Nat.sub_zero] at hcost1
      have h1 : res.2.length * μ ≤ n * μ := Nat.mul_le_mul_right μ hklen
      have h2 : res.1.length * (U_SF + μ) ≤ E_check.card * (U_SF + μ) :=
        Nat.mul_le_mul_right (U_SF + μ) hLlen
      have h3 : res.1.length * U_SF ≤ E_check.card * U_SF :=
        Nat.mul_le_mul_right U_SF hLlen
      have hsum : n * μ + E_check.card * (U_SF + μ) + E_check.card * U_SF =
          n * μ + E_check.card * (2 * U_SF + μ) := by ring
      omega

private theorem multigraph_eq_of_cutWeight_eq {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : V → V → ℕ} (h1 : IsMultigraph W₁) (h2 : IsMultigraph W₂)
    (hcut : ∀ S : Finset V, cutWeight W₁ S = cutWeight W₂ S) : W₁ = W₂ := by
  have hrow : ∀ u : V, rowDeg W₁ u = rowDeg W₂ u := by
    intro u
    have hsu := hcut {u}
    have hdeg : ∀ W : V → V → ℕ, IsMultigraph W → cutWeight W {u} = rowDeg W u := by
      intro W hW
      rw [cutWeight, rowDeg, Finset.sum_singleton, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        hW.2 u, zero_add]
      congr 1
      ext v
      simp [Finset.mem_sdiff, Finset.mem_erase]
    rw [hdeg W₁ h1, hdeg W₂ h2] at hsu
    exact hsu
  funext u v
  by_cases huv : u = v
  · subst huv; rw [h1.2 u, h2.2 u]
  · have hpair : ∀ W : V → V → ℕ, IsMultigraph W →
        cutWeight W {u, v} + 2 * W u v = rowDeg W u + rowDeg W v := by
      intro W hW
      rw [cutWeight, Finset.sum_pair huv]
      have hru : rowDeg W u = W u v + ∑ x ∈ Finset.univ \ {u, v}, W u x := by
        rw [rowDeg, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hW.2 u, zero_add,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
      have hrv : rowDeg W v = W v u + ∑ x ∈ Finset.univ \ {u, v}, W v x := by
        rw [rowDeg, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hW.2 v, zero_add,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_sdiff]
      have hsym := hW.1 u v
      omega
    have hp1 := hpair W₁ h1
    have hp2 := hpair W₂ h2
    have hcu := hcut {u, v}
    have hru := hrow u
    have hrv := hrow v
    omega

/-- Filtering the candidate list `L` by distinct `F_con`-components recovers the exact preserved
edge set and contracted weight matrix of `H = G / E_con`. -/
theorem filter_preservedEdges_and_contractedWeight {n : ℕ}
    {E_all E_con L F_con : Finset (Sym2 (Fin n))}
    (hjoins : ∀ u v : Fin n, Joins id (F_con : Set _) u v ↔ Joins id (E_con : Set _) u v)
    (hpre_sub : preservedEdges id E_all (E_con : Set _) ⊆ L)
    (hL_sub : L ⊆ E_all)
    [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    let L_pre := by
      classical
      exact L.filter fun e =>
        ¬Joins id (F_con : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2
    L_pre = preservedEdges id E_all (E_con : Set (Sym2 (Fin n))) ∧
    multigraphWeight (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n))))) L_pre =
      contractedWeight id E_all (E_con : Set (Sym2 (Fin n))) := by
  classical
  intro L_pre
  have hEq : L_pre = preservedEdges id E_all (E_con : Set (Sym2 (Fin n))) := by
    ext e
    simp only [L_pre, Finset.mem_filter, mem_preservedEdges_iff]
    constructor
    · rintro ⟨heL, hnot⟩
      refine ⟨hL_sub heL, (isPreservedEdge_iff id _ (edgeEndpoints_mk e).symm).mpr ?_⟩
      rw [ne_eq, contractMap_eq_iff]
      exact fun hj => hnot ((hjoins _ _).mpr hj)
    · rintro ⟨heE, hpre⟩
      refine ⟨hpre_sub ((mem_preservedEdges_iff id E_all _).mpr ⟨heE, hpre⟩), fun hj => ?_⟩
      exact (isPreservedEdge_iff id _ (edgeEndpoints_mk e).symm).mp hpre
        ((contractMap_eq_iff id _).mpr ((hjoins _ _).mp hj))
  refine ⟨hEq, ?_⟩
  rw [hEq]
  let π := contractMap id (E_con : Set (Sym2 (Fin n)))
  have hcon := isContractionOf_contractedWeight id E_all (E_con : Set (Sym2 (Fin n)))
  refine multigraph_eq_of_cutWeight_eq
    (isMultigraph_multigraphWeight (Sym2.map π) _) hcon.multigraph fun S => ?_
  rw [← cutWeight_pullbackCut hcon S, cutWeight_multigraphWeight, cutWeight_multigraphWeight]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_preservedEdges_iff, Finset.mem_sdiff, Finset.mem_univ,
    true_and, id_eq, mem_pullbackCut]
  constructor
  · rintro ⟨⟨heE, _⟩, a, haS, b, hbS, hmap⟩
    let u := (edgeEndpoints e).1
    let v := (edgeEndpoints e).2
    have huv : e = s(u, v) := (edgeEndpoints_mk e).symm
    rw [huv, Sym2.map_mk, Sym2.eq_iff] at hmap
    rcases hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨heE, u, hu ▸ haS, v, hv ▸ hbS, huv⟩
    · exact ⟨heE, v, hv ▸ haS, u, hu ▸ hbS, huv.trans Sym2.eq_swap⟩
  · rintro ⟨heE, u, huS, v, hvS, huv⟩
    have hne : π u ≠ π v := fun heq => hvS (by simpa [π, ← heq] using huS)
    exact ⟨⟨heE, (isPreservedEdge_iff id _ huv).mpr hne⟩,
      π u, huS, π v, hvS, by rw [huv, Sym2.map_mk]⟩

/-- **Proposition `proposition:contract` (Worst-Case, `main.tex`,
lines 479–513)**:
Given any worst-case `U_SF` realization `R_SF` of `dsfSpec n` and any worst-case `μ` realization
`R_M` of `membershipSpec n E_check` (where `E_pre ⊆ E_check` and `Disjoint E_check E_con`),
`contractClient` computes the exact preserved edges and contracted weight matrix `H = G / E_con`
and restores DSF to `G` in total cost at most `n * μ + |E_check| * (2 * U_SF + μ)`. -/
theorem proposition_contract {n U_SF μ : ℕ} {C_SF C_M τ_SF τ_M : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {E_check : Finset (Sym2 (Fin n))}
    {exec_M : Execution (membershipSpec n E_check) C_M τ_M}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_M : StateTransitionImpl (membershipSpec n E_check) exec_M)
    {w_SF : τ_SF → ℕ} {w_M : τ_M → ℕ}
    (B_SF : Bound R_SF w_SF (fun _ _ => U_SF))
    (B_M : Bound R_M w_M (fun _ _ => μ))
    {s₀ : DSFState n} {c₀ : C_SF} {m₀ : C_M}
    (hr_SF : R_SF.rep s₀ c₀) (hr_M : R_M.rep () m₀)
    {E_con : Finset (Sym2 (Fin n))}
    (hEcon : E_con ⊆ s₀.edges)
    (hpre_sub : preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ⊆ E_check)
    (hdisj_check : Disjoint E_check E_con)
    [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    ∃ (E_out : Finset (Sym2 (Fin n))) (s' : DSFState n) (c' : C_SF) (cost : ℕ),
      s'.edges = s₀.edges ∧ R_SF.rep s' c' ∧
      E_out = preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ∧
      multigraphWeight (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n))))) E_out =
        contractedWeight id s₀.edges (E_con : Set (Sym2 (Fin n))) ∧
      cost ≤ n * μ + E_check.card * (2 * U_SF + μ) := by
  classical
  have hvp := contractClient_valid_and_post (U_SF := U_SF) (μ := μ) hEcon hpre_sub hdisj_check
    (Finset.nodup_toList s₀.forest) (Finset.toList_toFinset s₀.forest)
  let R_prod := implProd R_SF R_M
  have B_prod : Bound R_prod (sumWeight w_SF w_M) (contractCharge n E_check U_SF μ) :=
    boundProd B_SF B_M
  have hr_prod : R_prod.rep (s₀, ()) (c₀, m₀) :=
    (implProd_rep_iff R_SF R_M _ _).mpr ⟨hr_SF, hr_M⟩
  obtain ⟨res, c_end, ts, hexec⟩ := exists_executes_of_demonicValid R_prod hr_prod hvp.1
  obtain ⟨st', tr, hrun, hr', _, hcost⟩ := B_prod.demonic hr_prod hvp.1 hexec
  obtain ⟨hE', hjoins, hpre_in, hL_sub, hbud⟩ := hvp.2 hrun
  have hfilt := filter_preservedEdges_and_contractedWeight hjoins hpre_in
    (hL_sub.trans Finset.inter_subset_right)
  exact ⟨_, st'.1, c_end.1, total (sumWeight w_SF w_M) ts, hE',
    ((implProd_rep_iff R_SF R_M _ _).mp hr').1, hfilt.1, hfilt.2,
    hcost.trans hbud⟩

/-- **Proposition `proposition:contract` (Amortized, `main.tex`,
lines 479–513)**:
Amortized counterpart for any amortized `U_SF` realization `(R_SF, Φ_SF)` of `dsfSpec n`. -/
theorem proposition_contract_amortized {n U_SF μ : ℕ} {C_SF C_M τ_SF τ_M : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {E_check : Finset (Sym2 (Fin n))}
    {exec_M : Execution (membershipSpec n E_check) C_M τ_M}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_M : StateTransitionImpl (membershipSpec n E_check) exec_M)
    {w_SF : τ_SF → ℕ} {w_M : τ_M → ℕ}
    {Φ_SF : DSFState n → C_SF → ℕ}
    (A_SF : Amortized R_SF w_SF Φ_SF (fun _ _ => U_SF))
    (B_M : Bound R_M w_M (fun _ _ => μ))
    {s₀ : DSFState n} {c₀ : C_SF} {m₀ : C_M}
    (hr_SF : R_SF.rep s₀ c₀) (hr_M : R_M.rep () m₀)
    {E_con : Finset (Sym2 (Fin n))}
    (hEcon : E_con ⊆ s₀.edges)
    (hpre_sub : preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ⊆ E_check)
    (hdisj_check : Disjoint E_check E_con)
    [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    ∃ (E_out : Finset (Sym2 (Fin n))) (s' : DSFState n) (c' : C_SF) (cost : ℕ),
      s'.edges = s₀.edges ∧ R_SF.rep s' c' ∧
      E_out = preservedEdges id s₀.edges (E_con : Set (Sym2 (Fin n))) ∧
      multigraphWeight (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n))))) E_out =
        contractedWeight id s₀.edges (E_con : Set (Sym2 (Fin n))) ∧
      cost + Φ_SF s' c' ≤ n * μ + E_check.card * (2 * U_SF + μ) + Φ_SF s₀ c₀ := by
  classical
  have hvp := contractClient_valid_and_post (U_SF := U_SF) (μ := μ) hEcon hpre_sub hdisj_check
    (Finset.nodup_toList s₀.forest) (Finset.toList_toFinset s₀.forest)
  let R_prod := implProd R_SF R_M
  have A_M : Amortized R_M w_M (fun _ _ => 0) (fun _ _ => μ) :=
    { step := fun hr hv he => by
        obtain ⟨s', hst, hr'⟩ := R_M.correct hr hv he
        exact ⟨s', hst, hr', by simpa using B_M hr hv he⟩ }
  have A_prod := amortizedProd A_SF A_M
  have hr_prod : R_prod.rep (s₀, ()) (c₀, m₀) :=
    (implProd_rep_iff R_SF R_M _ _).mpr ⟨hr_SF, hr_M⟩
  obtain ⟨res, c_end, ts, hexec⟩ := exists_executes_of_demonicValid R_prod hr_prod hvp.1
  obtain ⟨st', tr, hrun, hr', _, hpot⟩ := A_prod.demonic hr_prod hvp.1 hexec
  obtain ⟨hE', hjoins, hpre_in, hL_sub, hbud⟩ := hvp.2 hrun
  have hbud' : (specProd (dsfSpec n) (membershipSpec n E_check)).totalCostTranscript
      (sumCharge (fun _ _ => U_SF) (fun _ _ => μ)) (s₀, ()) tr ≤
      n * μ + E_check.card * (2 * U_SF + μ) := hbud
  have hfilt := filter_preservedEdges_and_contractedWeight hjoins hpre_in
    (hL_sub.trans Finset.inter_subset_right)
  exact ⟨_, st'.1, c_end.1, total (sumWeight w_SF w_M) ts, hE',
    ((implProd_rep_iff R_SF R_M _ _).mp hr').1, hfilt.1, hfilt.2, by
    dsimp only at hpot
    exact hpot.trans (Nat.add_le_add_right hbud' _)⟩

end ContractAlgorithm

end Papers.arxiv_2509_05157
